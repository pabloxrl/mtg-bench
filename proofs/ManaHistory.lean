import InteractionDecisionPhase
import InteractionResourceQuiet
import ActivatedManaTrace

open Aeneas Aeneas.Std mtg_engine
namespace ManaHistory
open ManaGame

@[simp] theorem advance_board (g : Game) (p : Player) :
    boardAt (Mulligan.advanceGame g) p = boardAt g p := by
  unfold Mulligan.advanceGame
  split_ifs <;> rfl

/-- Opening redraws and bottom ordering do not create or consume mana sources. -/
theorem declared_counts {g m r} (h : OpeningTransition.DeclarationEffect g m r) : Counts g r := by
  unfold OpeningTransition.DeclarationEffect at h
  dsimp only at h
  split at h
  · subst r; intro p; exact ⟨rfl,rfl⟩
  · obtain ⟨ss,rr,kk,mm,bb,hs,rfl⟩ := h
    intro p
    have hb := hs (OpeningTransition.actorFin p)
    have he : (OpeningRound.get ss (OpeningTransition.actorFin p)).board =
        (OpeningRound.get g.seats (OpeningTransition.actorFin p)).board := by
      unfold OpeningRound.Resolved at hb
      split at hb
      · exact hb.1.2.2.1
      · rw [hb.1]
    change lands (boardAt _ p) = lands (boardAt g p) ∧ ready (boardAt _ p) = ready (boardAt g p)
    rw [advance_board]
    simp only [OpeningTransition.actor_get] at he
    change (TurnCleanup.seatAt {g with seats := ss} p).board = (TurnCleanup.seatAt g p).board at he
    change lands (boardAt {g with seats := ss} p) = _ ∧ ready (boardAt {g with seats := ss} p) = _
    simp only [boardAt,he,and_self]

theorem bottom_counts {g i r} (h : OpeningTransition.BottomEffect g i r) : Counts g r := by
  obtain ⟨hand,library,b,hh,hl,hb,rfl⟩ := h
  intro p
  change lands (boardAt _ p) = _ ∧ ready (boardAt _ p) = _
  rw [advance_board]
  cases ha : g.actor <;> cases p <;>
    simp [boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.player,TwoDeck.atPlayer,Array.set_val_eq,
      OpeningTransition.actorIndex,OpeningRound.get,OpeningTransition.actorFin,ha]

@[simp] theorem discarded_board (g : Game) (hand graveyard : alloc.vec.Vec cards.Card) (p : Player) :
    boardAt (TurnAPI.discarded g hand graveyard) p = boardAt g p := by
  cases ha : g.actor <;> cases p <;>
    simp [boardAt,TurnAPI.discarded,TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.player,TwoDeck.atPlayer,
      Array.set_val_eq,OpeningTransition.actorIndex,DeploymentAPI.seat,
      OpeningRound.get,OpeningTransition.actorFin,ha]

@[simp] theorem advance_mana (g : Game) : (Mulligan.advanceGame g).mana = g.mana := by
  unfold Mulligan.advanceGame
  split_ifs <;> rfl

theorem declared_mana {g m r} (h : OpeningTransition.DeclarationEffect g m r) : r.mana = g.mana := by
  unfold OpeningTransition.DeclarationEffect at h
  dsimp only at h
  split at h
  · rw [h]; rfl
  · obtain ⟨ss,rr,kk,mm,bb,resolved,frame⟩ := h
    rw [frame,advance_mana]
    rfl

theorem bottom_mana {g i r} (h : OpeningTransition.BottomEffect g i r) : r.mana = g.mana := by
  obtain ⟨hand,library,bottom,a,b,c,frame⟩ := h
  rw [frame,advance_mana]

abbrev legacyCleanupEvents := InteractionResourceWindows.cleanupEvents

theorem legacy_cleanup_trace {g r} (empty : InteractionResourceBoundary.Empty g)
    (h : TurnCleanup.Effect g r) (p : Player) :
    ManaTrace.Expanded (Projection g p) (legacyCleanupEvents g r p) (Projection r p) := by
  have counts := cleaned h p
  have mana := InteractionResourceBoundary.cleanup_mana h
  have last : InteractionResources.pool r p = List.replicate 6 0 := by
    unfold InteractionResources.pool
    rw [mana]
    exact empty p
  unfold Projection boardAt
  rw [counts.1,counts.2,last]
  have zero : InteractionResources.total (List.replicate 6 0) 6 = 0 := by decide
  rw [zero]
  unfold legacyCleanupEvents InteractionResourceWindows.cleanupEvents
  split
  · exact .boundary (.nil _)
  · exact .boundary (.untap (.nil _))

noncomputable def cleanupEvents (g r : Game) (p : Player) : List ManaAbilityTrace.Event :=
  (legacyCleanupEvents g r p).map ManaAbilityTrace.legacy

theorem cleanup_trace {g r} (empty : InteractionResourceBoundary.Empty g)
    (h : TurnCleanup.Effect g r) (p : Player) :
    ManaAbilityTrace.Expanded (Projection g p) (cleanupEvents g r p) (Projection r p) :=
  ManaAbilityTrace.lift (legacy_cleanup_trace empty h p)

theorem counts_trace {g r} (h : Counts g r) (mana : r.mana = g.mana) (p : Player) :
    ManaAbilityTrace.Expanded (Projection g p) [] (Projection r p) := by
  have counts := h p
  unfold Projection boardAt InteractionResources.pool
  rw [counts.1,counts.2,mana]
  exact .nil _

theorem menu_attack_phase {decks g actions i} (domain : ActivatedGlobal.Inv decks g)
    (menu : InterfaceMenu.Menu g actions) (member : Action.Attack i ∈ actions) :
    g.phase = .Attack := (InteractionDecisionPhase.closed domain (by trivial) menu member).2

/-- The full labeled history retains the typed source, payment, target and pass
choices. This auxiliary count projection erases source identity only. -/
noncomputable def events (g : Game) (a : Action) (r : Game) (p : Player) : List ManaAbilityTrace.Event :=
  match a with
  | .CastPaid _ payment | .CastTargeted _ payment _ =>
      if p = g.actor then [.spend (InteractionResources.total (InteractionMana.amounts payment) 6)] else []
  | .PlayLand _ => if p = g.actor then [.land] else []
  | .Activate id payment _ => ActivatedManaEvents.events g id payment p
  | .Pass => (InteractionResourceWindows.passEvents g r p).map ManaAbilityTrace.legacy
  | .Discard _ => cleanupEvents g r p
  | _ => []

/-- Every actual action, including atomic rejection, admits its labeled resource
trace. Cleanup's empty-pool condition is preserved separately from turn safety. -/
theorem transition {decks g} (h : InterfaceSafety.Domain decks g) (quiet : InteractionResourceQuiet.Ready g)
    (actor : Player) (a : Action) :
    Game.apply g actor a ⦃ r =>
      (r.1 = .Ok () → ∀ p, ManaAbilityTrace.Expanded (Projection g p) (events g a r.2 p) (Projection r.2 p)) ∧
      (∀ error, r.1 = .Err error → ∀ p, ManaAbilityTrace.Expanded (Projection g p) [] (Projection r.2 p)) ⦄ := by
  obtain ⟨r,hr,hstep⟩ := InterfaceClone.returns (Composition.step_refines h actor a)
  rw [hr,WP.spec_ok]
  constructor
  · intro hok p
    have he := hstep.1.2.2 hok
    obtain ⟨ho,ha,actions,hm,hmem⟩ := hstep.1.1.mp hok
    cases a with
    | PlaceTrigger _ _ | RemoveUnplaceableTrigger _ => exact False.elim he
    | CastPaid i payment => by_cases hp : p = g.actor <;> simpa [events,ManaAbilityTrace.legacy,hp] using ManaAbilityTrace.lift (cast_trace he p)
    | CastTargeted i payment targets => by_cases hp : p = g.actor <;> simpa [events,ManaAbilityTrace.legacy,hp] using ManaAbilityTrace.lift (cast_trace he p)
    | ActivateMana id => exact ManaAbilityTrace.lift (InteractionResourceActivation.trace he p)
    | Activate id payment targets => exact ActivatedManaEvents.trace (h ho).state.live.combat.turn.state.core he p
    | PlayLand i =>
      have hc := land_step h actor i
      rw [hr,WP.spec_ok] at hc
      by_cases hp : p = g.actor <;> simpa [events,ManaAbilityTrace.legacy,hp] using ManaAbilityTrace.lift (hc hok p)
    | Keep | Mulligan => exact counts_trace (declared_counts he.1) (declared_mana he.1) p
    | Bottom i => exact counts_trace (bottom_counts he) (bottom_mana he) p
    | Concede => rw [he]; exact .nil _
    | Attack id =>
      have closed := InteractionDecisionPhase.closed h (by trivial) hm hmem
      have phase : g.phase = .Attack := closed.2
      have hm' : actions = CombatAPI.attackMenu g := by
        simpa [InterfaceMenu.Menu,ho,closed.1,phase] using hm
      have counts := attacked (h ho).state.live.combat.turn.state.core (hm' ▸ hmem) he
      have mana : r.2.mana = g.mana := by
        obtain ⟨n,p,board,combat,a,b,c,d,e,frame⟩ := he
        rw [frame]
      exact counts_trace counts mana p
    | Block blocker attacker =>
      obtain ⟨n,c,blockers,assigned,combat,a,b,d,e,f,j,frame⟩ := he
      rw [frame]; exact .nil _
    | FinishAttacks | FinishBlocks => rw [he]; exact .nil _
    | Assign attacker blocker =>
      obtain ⟨i,k,c,v,a,b,d,e,f,transition⟩ := he
      have counts := advanced transition
      have mana := InteractionResourceBoundary.advanced_mana transition
      exact counts_trace counts mana p
    | AssignPlayer attacker =>
      obtain ⟨i,c,v,a,b,d,e,transition⟩ := he
      have counts := advanced transition
      have mana := InteractionResourceBoundary.advanced_mana transition
      exact counts_trace counts mana p
    | Pass => exact ManaAbilityTrace.lift (InteractionResourceWindows.pass_trace (h ho).state.live.combat.turn.state.core quiet.2 he p)
    | Discard i =>
      obtain ⟨hand,grave,hh,hgrave,cleanup⟩ := he
      have phase : g.phase = .Cleanup :=
        (InteractionDecisionPhase.closed h (by trivial) hm hmem).2
      have empty : InteractionResourceBoundary.Empty (TurnAPI.discarded g hand grave) := quiet.1 phase
      have trace := cleanup_trace empty cleanup p
      have same : Projection (TurnAPI.discarded g hand grave) p = Projection g p := by
        unfold Projection
        rw [discarded_board]
        rfl
      rw [same] at trace
      exact trace
  · intro error he p
    rw [hstep.1.2.1 error he]
    exact .nil _

/-- Concatenation preserves explicit activations and all expiration boundaries. -/
theorem append {s es mid fs last} (h : ManaAbilityTrace.Expanded s es mid)
    (k : ManaAbilityTrace.Expanded mid fs last) : ManaAbilityTrace.Expanded s (es ++ fs) last := by
  induction h with
  | nil => exact k
  | tap h ih => exact .tap (ih k)
  | spend hn h ih => exact .spend hn (ih k)
  | boundary h ih => exact .boundary (ih k)
  | land h ih => exact .land (ih k)
  | untap h ih => exact .untap (ih k)
  | produce h ih => exact .produce (ih k)

noncomputable def label (g : Game) (a : Action) (result : core.result.Result Unit errors.ActionError)
    (r : Game) (p : Player) : List ManaAbilityTrace.Event :=
  match result with | .Ok _ => events g a r p | .Err _ => []

/-- The event log is tied to each independent rules step, including rejections;
it is not an arbitrary resource path chosen only to match endpoint counts. -/
inductive Labeled : Game → List (Player × Action) → (Player → List ManaAbilityTrace.Event) → Game → Prop where
  | nil (g) : Labeled g [] (fun _ => []) g
  | cons {g actor a result mid xs es last} : Composition.Step g actor a result mid →
      Labeled mid xs es last →
      Labeled g ((actor,a)::xs) (fun p => label g a result mid p ++ es p) last

theorem history {decks g} (h : InterfaceSafety.Domain decks g) (quiet : InteractionResourceQuiet.Ready g) (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ last => InterfaceSafety.Domain decks last ∧
      ∃ es, Labeled g xs es last ∧ ∀ p,
        ManaAbilityTrace.Expanded (Projection g p) (es p) (Projection last p) ⦄ := by
  induction xs generalizing g with
  | nil =>
    simp only [InterfaceReplay.replay,WP.spec_ok]
    exact ⟨h,_,.nil g,fun p => .nil _⟩
  | cons x xs ih =>
    obtain ⟨r,hr,hs⟩ := InterfaceClone.returns (Composition.step_refines h x.1 x.2)
    have ht := transition h quiet x.1 x.2
    have next_quiet := InteractionResourceQuiet.preserves_ready h quiet x.1 x.2
    rw [hr,WP.spec_ok] at next_quiet
    rw [hr] at ht
    simp only [WP.spec_ok] at ht
    have first : ∀ p, ManaAbilityTrace.Expanded (Projection g p) (label g x.2 r.1 r.2 p) (Projection r.2 p) := by
      cases he : r.1 with
      | Ok u => cases u; exact ht.1 he
      | Err e => exact ht.2 e he
    simp only [InterfaceReplay.replay,hr,bind_ok]
    apply WP.spec_mono (ih hs.2 next_quiet)
    rintro last ⟨hl,es,hh,hm⟩
    exact ⟨hl,_,.cons hs.1 hh,fun p => append (first p) (hm p)⟩

/-- Every finite typed runtime history has a matching explicit resource history
from initialization. Both players' endpoint budgets are exact. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial xs) ⦃ last =>
      InterfaceSafety.Domain (OpeningRound.get decks) last ∧
      ∃ initial es, Composition.Initial seed decks initial ∧ Labeled initial xs es last ∧
        ∀ p, ManaAbilityTrace.Expanded (Projection initial p) (es p) (Projection last p) ⦄ := by
  step with Composition.initial_refines seed decks legacy as ⟨initial,hi,hinit⟩
  apply WP.spec_mono (history hinit (InteractionResourceQuiet.initial_ready hi) xs)
  rintro last ⟨hl,es,hh,hm⟩
  exact ⟨hl,initial,es,hi,hh,hm⟩

/-- Public observations expose the actual land counts; hidden zones and RNG
are not needed to recover the resource projection. -/
def observed (o : Observation) (p : Player) : ManaTrace.Resources :=
  let board := (TwoDeck.atPlayer o.boards (TwoDeck.player p)).val
  ⟨lands board,ready board,InteractionResources.total (InteractionMana.amounts (TwoDeck.atPlayer o.mana (TwoDeck.player p))) 6⟩

theorem observed_view (g : Game) (viewer p : Player) (actions : alloc.vec.Vec Action) :
    observed (InterfaceObserve.view g viewer actions) p = Projection g p := by
  cases p <;> rfl

theorem observation {decks g} (h : InterfaceSafety.Domain decks g) (viewer : Player) :
    Game.observe g viewer ⦃ o => ∀ p, observed o p = Projection g p ⦄ := by
  apply WP.spec_mono (Composition.observation_refines h viewer)
  rintro o ⟨actions,hm,rfl⟩ p
  exact observed_view g viewer p actions

/-- The initialized resource history terminates at the budgets seen by either
actual observer, not merely at an unconnected specification endpoint. -/
theorem initialized_observation (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) (viewer : Player) :
    (do let initial ← Game.new seed decks
        let last ← InterfaceReplay.replay initial xs
        let o ← Game.observe last viewer
        .ok (last,o)) ⦃ r =>
      ∃ initial es, Composition.Initial seed decks initial ∧ Labeled initial xs es r.1 ∧
        (∀ p, ManaAbilityTrace.Expanded ⟨0,0,0⟩ (es p) (observed r.2 p)) ∧
        Composition.ObservationSpec r.1 viewer r.2 ⦄ := by
  step with Composition.initial_refines seed decks legacy as ⟨initial,hi,hinit⟩
  step with history hinit (InteractionResourceQuiet.initial_ready hi) xs as ⟨last,hl,es,hh,hm⟩
  step with Composition.observation_refines hl viewer as ⟨o,ho⟩
  obtain ⟨actions,hmenu,he⟩ := ho
  refine ⟨initial,es,hi,hh,?_,actions,hmenu,he⟩
  intro p
  have hb := (hi.2.2 (TwoDeck.player p)).2.2.2.2.1
  have pools := hi.2.1
  rcases pools with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pools⟩
  have zero : InteractionResources.pool initial p = List.replicate 6 0 := by
    simp [InteractionResources.pool,InteractionMana.amounts,pools (TwoDeck.player p)]
  have hz : Projection initial p = ⟨0,0,0⟩ := by
    change (TurnCleanup.seatAt initial p).board.val = [] at hb
    simp only [Projection,boardAt,hb,lands,ready,List.filter_nil,List.length_nil,zero]
    rfl
  rw [he,observed_view,← hz]
  exact hm p

#print axioms transition
#print axioms initialized
#print axioms initialized_observation
end ManaHistory
