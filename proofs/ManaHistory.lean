import ManaGame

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
    simp [boardAt,TurnCleanup.seatAt,TwoDeck.player,TwoDeck.atPlayer,Array.set_val_eq,
      OpeningTransition.actorIndex,OpeningRound.get,OpeningTransition.actorFin,ha]

@[simp] theorem discarded_board (g : Game) (hand graveyard : alloc.vec.Vec cards.Card) (p : Player) :
    boardAt (TurnAPI.discarded g hand graveyard) p = boardAt g p := by
  cases ha : g.actor <;> cases p <;>
    simp [boardAt,TurnAPI.discarded,TurnCleanup.seatAt,TwoDeck.player,TwoDeck.atPlayer,
      Array.set_val_eq,OpeningTransition.actorIndex,DeploymentAPI.seat,
      OpeningRound.get,OpeningTransition.actorFin,ha]

/-- Resource events retain phase expiration and next-turn untap boundaries. -/
def cleanupEvents (g r : Game) (p : Player) : List ManaTrace.Event :=
  if r.turn = g.turn ∨ p ≠ Foundation.other g.active then [.boundary] else [.boundary,.untap]

theorem cleanup_trace {g r} (h : TurnCleanup.Effect g r) (p : Player) :
    ManaTrace.Expanded (Projection g p) (cleanupEvents g r p) (Projection r p) := by
  have hc := cleaned h p
  apply ManaTrace.expand
  change ManaTrace.Collapsed (lands (boardAt g p)) (ready (boardAt g p)) _ _ _
  change lands (boardAt r p) = _ ∧ ready (boardAt r p) = _ at hc
  rw [hc.1,hc.2]
  unfold cleanupEvents
  split
  · exact .boundary (.nil _ _)
  · exact .boundary (.untap (.nil _ _))

theorem counts_trace {g r} (h : Counts g r) (p : Player) :
    ManaTrace.Expanded (Projection g p) [] (Projection r p) := by
  have hc := h p
  have he : Projection r p = Projection g p := by
    unfold Projection boardAt
    rw [hc.1,hc.2]
  rw [he]
  exact .nil _

theorem menu_attack_phase {g actions i} (hm : InterfaceMenu.Menu g actions)
    (ha : Action.Attack i ∈ actions) : g.phase = .Attack := by
  cases ho : g.outcome with
  | some o => simp [InterfaceMenu.Menu,ho] at hm; simp_all
  | none =>
    cases hp : g.phase with
    | Main1 | Main2 =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rw [hm] at ha
      simp only [DeploymentMenus.menu,DeploymentMenus.menuPrefix,List.mem_append,
        List.mem_cons,List.mem_singleton,reduceCtorEq,List.not_mem_nil,false_or,or_false,List.mem_flatMap] at ha
      obtain ⟨j,hj,hchoice⟩ := ha
      unfold DeploymentMenus.choices at hchoice
      split at hchoice
      · simp at hchoice
      · split_ifs at hchoice <;> simp_all
    | Mulligan =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rw [hm] at ha
      split at ha <;> simp_all
    | Bottom =>
      simp [InterfaceMenu.Menu,ho,hp,OpeningActions.bottoms] at hm
      rw [hm] at ha; simp at ha
    | Attack => rfl
    | Block =>
      simp [InterfaceMenu.Menu,ho,hp,CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices] at hm
      rw [hm] at ha
      simp only [List.mem_append,List.mem_cons,List.mem_singleton,reduceCtorEq,List.not_mem_nil,false_or,or_false,List.mem_flatMap] at ha
      obtain ⟨p,hp,hcast⟩ := ha
      unfold CombatMenus.blockChoices at hcast
      split_ifs at hcast <;> simp_all
    | Damage =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rcases hm with ⟨_,he⟩ | ⟨j,c,_,_,he⟩ <;> rw [he] at ha <;> simp [AdvancedMenus.choices] at ha
    | Cleanup =>
      simp [InterfaceMenu.Menu,ho,hp,TurnMenus.discards] at hm
      rw [hm] at ha; simp at ha


def events (g : Game) (a : Action) (r : Game) (p : Player) : List ManaTrace.Event :=
  match a with
  | .Cast i => if p = g.actor then [.spend (ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]!)] else []
  | .PlayLand _ => if p = g.actor then [.land] else []
  | .Pass => if g.phase = .Main1 then [.boundary] else cleanupEvents g r p
  | .Discard _ => if r.turn = g.turn then [] else cleanupEvents g r p
  | .FinishAttacks | .FinishBlocks => [.boundary]
  | .Assign _ _ | .AssignPlayer _ => if r.phase = .Main2 then [.boundary] else []
  | _ => []

theorem counts_boundary {g r} (h : Counts g r) (p : Player) :
    ManaTrace.Expanded (Projection g p) [.boundary] (Projection r p) :=
  .boundary (counts_trace h p)

/-- Every actual action, including atomic rejection, admits its labeled resource
trace. All loop and state preconditions come from the preserved domain. -/
theorem transition {decks g} (h : InterfaceSafety.Domain decks g) (actor : Player) (a : Action) :
    Game.apply g actor a ⦃ r =>
      (r.1 = .Ok () → ∀ p, ManaTrace.Expanded (Projection g p) (events g a r.2 p) (Projection r.2 p)) ∧
      (∀ error, r.1 = .Err error → ∀ p, ManaTrace.Expanded (Projection g p) [] (Projection r.2 p)) ⦄ := by
  obtain ⟨r,hr,hstep⟩ := InterfaceClone.returns (Composition.step_refines h actor a)
  rw [hr]
  simp only [WP.spec_ok]
  constructor
  · intro hok p
    have he := hstep.1.2.2 hok
    obtain ⟨ho,ha,actions,hm,hmem⟩ := hstep.1.1.mp hok
    cases a with
    | Cast i =>
      have hc := cast_step h actor i
      rw [hr] at hc
      simp only [WP.spec_ok] at hc
      exact hc hok p
    | PlayLand i =>
      have hc := land_step h actor i
      rw [hr] at hc
      simp only [WP.spec_ok] at hc
      exact hc hok p
    | Keep => exact counts_trace (declared_counts he.1) p
    | Mulligan => exact counts_trace (declared_counts he.1) p
    | Bottom i => exact counts_trace (bottom_counts he) p
    | Concede =>
      rw [he]
      exact .nil _
    | Attack id =>
      have hp := menu_attack_phase hm hmem
      have hm' : actions = CombatAPI.attackMenu g := by simpa [InterfaceMenu.Menu,ho,hp] using hm
      exact counts_trace (attacked h.state.toInv (hm' ▸ hmem) he) p
    | Block blocker attacker =>
      obtain ⟨n,c,blockers,assigned,combat,hn,hc,hca,hb,has,hcomb,he⟩ := he
      rw [he]
      exact .nil _
    | FinishAttacks =>
      simp only [Composition.Effect] at he
      split at he <;> rw [he] <;> exact .boundary (.nil _)
    | FinishBlocks =>
      obtain ⟨initial,_,hf,had⟩ := he
      have hc := advanced had
      rw [hf] at hc
      exact counts_boundary hc p
    | Assign attacker blocker =>
      obtain ⟨i,k,c,v,hc,hatt,hb,hk,hv,had⟩ := he
      have hc := advanced had p
      have hf : Counts g r.2 := by intro q; exact advanced had q
      simp only [events]
      split <;> first | exact counts_boundary hf p | exact counts_trace hf p
    | AssignPlayer attacker =>
      obtain ⟨i,c,v,hc,hatt,hpermit,hv,had⟩ := he
      have hc := advanced had p
      have hf : Counts g r.2 := by intro q; exact advanced had q
      simp only [events]
      split <;> first | exact counts_boundary hf p | exact counts_trace hf p
    | Pass =>
      simp only [Composition.Effect] at he
      simp only [events]
      split at he
      · rename_i hp
        rw [if_pos hp,he]
        exact .boundary (.nil _)
      · rename_i hp
        rw [if_neg hp]
        exact cleanup_trace he p
    | Discard i =>
      obtain ⟨hand,grave,hh,hgrave,hcleanup⟩ := he
      have hc := cleanup_trace hcleanup p
      have counts := cleaned hcleanup p
      change lands (boardAt r.2 p) = _ ∧ ready (boardAt r.2 p) = _ at counts
      change lands (boardAt r.2 p) = lands (boardAt (TurnAPI.discarded g hand grave) p) ∧
        ready (boardAt r.2 p) = (if r.2.turn = g.turn ∨ p ≠ Foundation.other g.active then
          ready (boardAt (TurnAPI.discarded g hand grave) p) else lands (boardAt (TurnAPI.discarded g hand grave) p)) at counts
      rw [discarded_board] at counts
      simp only [events]
      split
      · rename_i ht
        have he : Projection r.2 p = Projection g p := by
          unfold Projection
          rw [counts.1,counts.2]
          simp only [ht,true_or,↓reduceIte]
        rw [he]; exact .nil _
      · have hproj : Projection (TurnAPI.discarded g hand grave) p = Projection g p := by
          unfold Projection
          rw [discarded_board]
        rw [hproj] at hc
        exact hc
  · intro error he p
    rw [hstep.1.2.1 error he]
    exact .nil _

/-- Concatenation preserves explicit activations and all expiration boundaries. -/
theorem append {s es mid fs last} (h : ManaTrace.Expanded s es mid)
    (k : ManaTrace.Expanded mid fs last) : ManaTrace.Expanded s (es ++ fs) last := by
  induction h with
  | nil => exact k
  | tap h ih => exact .tap (ih k)
  | spend hn h ih => exact .spend hn (ih k)
  | boundary h ih => exact .boundary (ih k)
  | land h ih => exact .land (ih k)
  | untap h ih => exact .untap (ih k)

def label (g : Game) (a : Action) (result : core.result.Result Unit errors.ActionError)
    (r : Game) (p : Player) : List ManaTrace.Event :=
  match result with | .Ok _ => events g a r p | .Err _ => []

/-- The event log is tied to each independent rules step, including rejections;
it is not an arbitrary resource path chosen only to match endpoint counts. -/
inductive Labeled : Game → List (Player × Action) → (Player → List ManaTrace.Event) → Game → Prop where
  | nil (g) : Labeled g [] (fun _ => []) g
  | cons {g actor a result mid xs es last} : Composition.Step g actor a result mid →
      Labeled mid xs es last →
      Labeled g ((actor,a)::xs) (fun p => label g a result mid p ++ es p) last

theorem history {decks g} (h : InterfaceSafety.Domain decks g) (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ last => InterfaceSafety.Domain decks last ∧
      ∃ es, Labeled g xs es last ∧ ∀ p,
        ManaTrace.Expanded (Projection g p) (es p) (Projection last p) ⦄ := by
  induction xs generalizing g with
  | nil =>
    simp only [InterfaceReplay.replay,WP.spec_ok]
    exact ⟨h,_,.nil g,fun p => .nil _⟩
  | cons x xs ih =>
    obtain ⟨r,hr,hs⟩ := InterfaceClone.returns (Composition.step_refines h x.1 x.2)
    have ht := transition h x.1 x.2
    rw [hr] at ht
    simp only [WP.spec_ok] at ht
    have first : ∀ p, ManaTrace.Expanded (Projection g p) (label g x.2 r.1 r.2 p) (Projection r.2 p) := by
      cases he : r.1 with
      | Ok u => cases u; exact ht.1 he
      | Err e => exact ht.2 e he
    simp only [InterfaceReplay.replay,hr,bind_ok]
    apply WP.spec_mono (ih hs.2)
    rintro last ⟨hl,es,hh,hm⟩
    exact ⟨hl,_,.cons hs.1 hh,fun p => append (first p) (hm p)⟩

/-- Every finite typed runtime history has a matching explicit resource history
from initialization. Both players' endpoint budgets are exact. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial xs) ⦃ last =>
      InterfaceSafety.Domain (OpeningRound.get decks) last ∧
      ∃ initial es, Composition.Initial seed decks initial ∧ Labeled initial xs es last ∧
        ∀ p, ManaTrace.Expanded (Projection initial p) (es p) (Projection last p) ⦄ := by
  step with Composition.initial_refines seed decks as ⟨initial,hi,hinit⟩
  apply WP.spec_mono (history hinit xs)
  rintro last ⟨hl,es,hh,hm⟩
  exact ⟨hl,initial,es,hi,hh,hm⟩

/-- Public observations expose the actual land counts; hidden zones and RNG
are not needed to recover the resource projection. -/
def observed (o : Observation) (p : Player) : ManaTrace.Resources :=
  let board := (TwoDeck.atPlayer o.boards (TwoDeck.player p)).val
  ⟨lands board,ready board,0⟩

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
    (xs : List (Player × Action)) (viewer : Player) :
    (do let initial ← Game.new seed decks
        let last ← InterfaceReplay.replay initial xs
        let o ← Game.observe last viewer
        .ok (last,o)) ⦃ r =>
      ∃ initial es, Composition.Initial seed decks initial ∧ Labeled initial xs es r.1 ∧
        (∀ p, ManaTrace.Expanded ⟨0,0,0⟩ (es p) (observed r.2 p)) ∧
        Composition.ObservationSpec r.1 viewer r.2 ⦄ := by
  step with Composition.initial_refines seed decks as ⟨initial,hi,hinit⟩
  step with history hinit xs as ⟨last,hl,es,hh,hm⟩
  step with Composition.observation_refines hl viewer as ⟨o,ho⟩
  obtain ⟨actions,hmenu,he⟩ := ho
  refine ⟨initial,es,hi,hh,?_,actions,hmenu,he⟩
  intro p
  have hb := (hi.2.2 (TwoDeck.player p)).2.2.2.2.1
  have hz : Projection initial p = ⟨0,0,0⟩ := by
    change (TurnCleanup.seatAt initial p).board.val = [] at hb
    simp only [Projection,boardAt,hb,lands,ready,List.filter_nil,List.length_nil]
  rw [he,observed_view,← hz]
  exact hm p

end ManaHistory
