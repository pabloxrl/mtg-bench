import ActivatedAcceptedEffect
import ActivatedGlobalObserve
import InterfaceReplay

open Aeneas Aeneas.Std mtg_engine
namespace Composition
open DeploymentAPI OpeningActions

abbrev Effect := ActivatedActionSpec.Effect

theorem accepted_effect {decks g} (h : InterfaceSafety.Domain decks g) (live : g.outcome = none)
    (actions : List Action) (menu : InterfaceMenu.Menu g actions) (action : Action) (member : action ∈ actions) :
    Game.apply g g.actor action ⦃ r => Effect g action r.2 ⦄ := by
  obtain ⟨actual,returned,specified⟩ := InteractionEffects.exact_result _ _ (ActivatedGlobalMenu.total decks g h)
  exact ActivatedAcceptedEffect.accepted decks g (h live) live action actual returned specified
    (by simpa only [InterfaceMenu.unique menu specified] using member)

/-- Typed rejection is a stutter. Accepted moves obey both the independent
menu/actor relation and the exact stage effect. -/
def Step (g : Game) (p : Player) (a : Action)
    (result : core.result.Result Unit errors.ActionError) (after : Game) : Prop :=
  (result = .Ok () ↔ ActivatedGlobalAPI.Legal g p a) ∧
  (∀ error, result = .Err error → after = g) ∧
  (result = .Ok () → ActivatedActionSpec.Effect g a after)

theorem step_refines {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (a : Action) :
    Game.apply g p a ⦃ r => Step g p a r.1 r.2 ∧ InterfaceSafety.Domain decks r.2 ⦄ := by
  obtain ⟨r,hr,hapi⟩ := InterfaceClone.returns (ActivatedGlobalAPI.applies decks g h p a)
  have hinv := ActivatedGlobalAPI.applies decks g h p a
  rw [hr] at hinv ⊢
  simp only [WP.spec_ok] at hinv ⊢
  refine ⟨⟨hapi.1,hapi.2.1,?_⟩,hinv.2.2⟩
  intro hok
  obtain ⟨ho,hp,actions,hm,ha⟩ := hapi.1.mp hok
  subst p
  obtain ⟨actual,returned,specified⟩ := InteractionEffects.exact_result _ _ (ActivatedGlobalMenu.total decks g h)
  have he := ActivatedAcceptedEffect.accepted decks g (h ho) ho a actual returned specified
    (by simpa only [InterfaceMenu.unique hm specified] using ha)
  simpa [hr] using he

/-- Finite histories retain every intermediate state and typed response. -/
inductive History : Game → List (Player × Action) → Game → Prop where
  | nil (g) : History g [] g
  | cons {g p a result middle xs last} : Step g p a result middle →
      History middle xs last → History g ((p,a)::xs) last

theorem history_refines {decks g} (h : InterfaceSafety.Domain decks g) (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ last => History g xs last ∧ InterfaceSafety.Domain decks last ⦄ := by
  induction xs generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro (History.nil g) h
  | cons x xs ih =>
    unfold InterfaceReplay.replay
    step with step_refines h x.1 x.2 as ⟨result,middle,he,hm⟩
    apply WP.spec_mono (ih hm)
    intro last hl
    exact ⟨History.cons he hl.1,hl.2⟩

/-- Exact initialized fields, including bookkeeping that a mere validity
predicate would not uniquely determine. -/
def InitialFields (g : Game) : Prop :=
  g.active = .One ∧ g.actor = .One ∧ g.phase = .Mulligan ∧ g.turn = 1#u16 ∧
  g.next_id = 0#u8 ∧ g.land_played = false ∧ g.combat.val = [] ∧
  g.kept = Array.repeat 2#usize false ∧ g.declarations = Array.repeat 2#usize none ∧
  g.mulligans = Array.repeat 2#usize 0#u8 ∧ g.bottom = Array.repeat 2#usize 0#u8 ∧
  g.outcome = none ∧ g.stack.val = [] ∧ g.priority_point = none ∧
  g.priority = ⟨g.active,g.active,false⟩ ∧ g.first_damage_step = false ∧
  g.early_participants.val = [] ∧
  ∀ p : TwoDeck.Player, (TwoDeck.atPlayer g.mana p).amounts.val = List.replicate 6 0#u16

def Initial (seed : U64) (decks : Array cards.Deck 2#usize) (g : Game) : Prop :=
  OpeningExact.InitialExact seed decks g ∧ InitialFields g ∧
    ∀ p, Opening.SeatOpening (TwoDeck.atPlayer decks p) (TwoDeck.atPlayer g.seats p)

theorem initial_fields (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => InitialFields g ⦄ := by
  unfold Game.new
  simp only [interaction.ManaPool.empty,interaction.PriorityWindow.new,triggers.Batch.new,bind_ok]
  step
  step
  step
  step
  simp [InitialFields,alloc.vec.Vec.new,TwoDeck.atPlayer,Array.repeat]

theorem initial_refines (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks))) :
    Game.new seed decks ⦃ g => Initial seed decks g ∧ InterfaceSafety.Domain (OpeningRound.get decks) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (OpeningExact.initial_exact seed decks)
    (WP.spec_and (initial_fields seed decks)
      (WP.spec_and (Opening.game_new_spec seed decks) (ActivatedGlobal.initialized seed decks legacy))))
  intro g h
  exact ⟨⟨h.1,h.2.1,h.2.2.1.1⟩,h.2.2.2⟩

/-- Initialization plus every typed call, for all seeds and ordered deck pairs in the prior twelve-recipe registry.
No invariant is supplied by the caller at any move. -/
theorem initialized_history (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ last =>
      ∃ initial, Initial seed decks initial ∧
        History initial xs last ∧ InterfaceSafety.Domain (OpeningRound.get decks) last ⦄ := by
  step with initial_refines seed decks legacy as ⟨g,hinitial,hg⟩
  apply WP.spec_mono (history_refines hg xs)
  intro last hl
  exact ⟨g,hinitial,hl⟩

/-- Observation specification uses only authorized fields and the independent
menu relation. Neither it nor History invokes the extracted observers. -/
def ObservationSpec (g : Game) (viewer : Player) (o : Observation) : Prop :=
  ∃ actions : alloc.vec.Vec Action,
    (if viewer = g.actor then InterfaceMenu.Menu g actions.val else actions.val = []) ∧
    o = InterfaceObserve.view g viewer actions

theorem observation_refines {decks g} (h : InterfaceSafety.Domain decks g) (viewer : Player) :
    Game.observe g viewer ⦃ o => ObservationSpec g viewer o ⦄ := by
  rw [InterfaceObserve.exact_view]
  by_cases hv : viewer = g.actor
  · simp only [hv,↓reduceIte]
    step with ActivatedGlobalMenu.total decks g h as ⟨actions,hm⟩
    exact ⟨actions,by simpa [hv] using hm,rfl⟩
  · simp only [hv,↓reduceIte,bind_ok,WP.spec_ok]
    exact ⟨_,by simp [hv,alloc.vec.Vec.new],rfl⟩

theorem initialized_observation (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) (viewer : Player) :
    (do let g ← Game.new seed decks
        let last ← InterfaceReplay.replay g xs
        let o ← Game.observe last viewer
        .ok (last,o)) ⦃ r =>
      (∃ initial, Initial seed decks initial ∧ History initial xs r.1) ∧
      InterfaceSafety.Domain (OpeningRound.get decks) r.1 ∧ ObservationSpec r.1 viewer r.2 ⦄ := by
  step with initial_refines seed decks legacy as ⟨g,hi,hg⟩
  step with history_refines hg xs as ⟨last,htrace,hlast⟩
  step with observation_refines hlast viewer as ⟨o,ho⟩
  exact ⟨⟨g,hi,htrace⟩,hlast,ho⟩

/-- Fork any state reached by a finite typed prefix. The extracted clone and
branch replay terminate; the retained original and sibling remain exactly the
prefix state, while every branch move refines the composed rules relation. -/
theorem initialized_isolation (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past branch : List (Player × Action)) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial past
        let original ← Game.Insts.CoreCloneClone.clone g
        let sibling ← Game.Insts.CoreCloneClone.clone g
        let copy ← Game.Insts.CoreCloneClone.clone g
        let changed ← InterfaceReplay.replay copy branch
        .ok (original,sibling,changed)) ⦃ r =>
      r.1 = r.2.1 ∧
      (∃ initial, Initial seed decks initial ∧ History initial past r.1) ∧
      History r.1 branch r.2.2 ∧
      InterfaceSafety.Domain (OpeningRound.get decks) r.1 ∧
      InterfaceSafety.Domain (OpeningRound.get decks) r.2.2 ⦄ := by
  step with initial_refines seed decks legacy as ⟨initial,hi,hinit⟩
  step with history_refines hinit past as ⟨g,hpast,hg⟩
  simp only [InterfaceClone.game,bind_ok]
  step with history_refines hg branch as ⟨changed,hbranch,hchanged⟩
  exact ⟨⟨initial,hi,hpast⟩,hbranch,hg,hchanged⟩

/-- All public rules operations are available on every reachable state, including
states reached through rejected or post-terminal calls. The caller supplies only
seed, deck pair and finite history, not any internal proof precondition. -/
theorem initialized_api (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      (Game.legal_actions g ⦃ actions => InterfaceMenu.Menu g actions.val ⦄) ∧
      (∀ p a, Game.apply g p a ⦃ r => Step g p a r.1 r.2 ∧
        InterfaceSafety.Domain (OpeningRound.get decks) r.2 ⦄) ∧
      (∀ viewer, Game.observe g viewer ⦃ o => ObservationSpec g viewer o ⦄) ∧
      Game.impl.actor g = .ok g.actor ∧ Game.impl.outcome g = .ok g.outcome ⦄ := by
  apply WP.spec_mono (initialized_history seed decks legacy xs)
  rintro g ⟨initial,hi,hh,hg⟩
  exact ⟨ActivatedGlobalMenu.total (OpeningRound.get decks) g hg,step_refines hg,observation_refines hg,rfl,rfl⟩

/-- Current observations depend only on authorized information even when the
two states come from different supported deck pairs, seeds and histories. -/
theorem initialized_information (seed seed' : U64)
    (decks decks' : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (legacy' : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks')))
    (xs ys : List (Player × Action)) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial xs
        let initial' ← Game.new seed' decks'
        let other ← InterfaceReplay.replay initial' ys
        .ok (g,other)) ⦃ r =>
      ∀ viewer, InterfaceInformation.Same viewer r.1 r.2 →
        Game.observe r.1 viewer = Game.observe r.2 viewer ⦄ := by
  step with initial_refines seed decks legacy as ⟨initial,hi,hinit⟩
  step with history_refines hinit xs as ⟨g,hh,hg⟩
  step with initial_refines seed' decks' legacy' as ⟨initial',hi',hinit'⟩
  step with history_refines hinit' ys as ⟨other,hh',ho⟩
  intro viewer hs
  exact ActivatedGlobalObserve.noninterference hs hg ho

#print axioms initialized_history
#print axioms initialized_api
#print axioms initialized_information
#print axioms initialized_isolation
end Composition
