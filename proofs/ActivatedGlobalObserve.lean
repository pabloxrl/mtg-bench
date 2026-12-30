import ActivatedGlobalReplay
import InterfaceObserve

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalObserve
open ActivatedGlobal InterfaceInformation

/-- The observer exposes only the independent public view and the actor's menu. -/
def ObservationSpec (g : Game) (viewer : Player) (o : Observation) : Prop :=
  ∃ actions : alloc.vec.Vec Action,
    (if viewer = g.actor then InterfaceMenu.Menu g actions.val else actions.val = []) ∧
    o = InterfaceObserve.view g viewer actions

@[step] theorem observes (decks : Fin 2 → cards.Deck) (g : Game) (h : Inv decks g) (viewer : Player) :
    Game.observe g viewer ⦃ o => ObservationSpec g viewer o ⦄ := by
  rw [InterfaceObserve.exact_view]
  by_cases actor : viewer = g.actor
  · simp only [actor,↓reduceIte]
    step with ActivatedGlobalMenu.total decks g h as ⟨actions,menu⟩
    exact ⟨actions,by simpa [actor] using menu,rfl⟩
  · simp only [actor,↓reduceIte,bind_ok,WP.spec_ok]
    exact ⟨_,by simp [actor,alloc.vec.Vec.new],rfl⟩

theorem menus_equal {v g other decks decks'} (same : Same v g other) (actor : v = g.actor)
    (h : Inv decks g) (h' : Inv decks' other) :
    Game.legal_actions g = Game.legal_actions other := by
  obtain ⟨a,actual,menu⟩ := InteractionEffects.exact_result _ _ (ActivatedGlobalMenu.total decks g h)
  obtain ⟨b,actual',menu'⟩ := InteractionEffects.exact_result _ _ (ActivatedGlobalMenu.total decks' other h')
  have equal := InterfaceMenu.unique (menu_transport same actor menu) menu'
  have vector : a = b := by apply alloc.vec.Vec.ext; exact equal
  rw [actual,actual',vector]

/-- Library order, hidden hands and RNG cannot affect the current authorized
    observation, including the complete activated-ability menu. -/
theorem noninterference {v g other decks decks'} (same : Same v g other)
    (h : Inv decks g) (h' : Inv decks' other) :
    Game.observe g v = Game.observe other v := by
  rw [InterfaceObserve.exact_view,InterfaceObserve.exact_view]
  by_cases actor : v = g.actor
  · have actor' : v = other.actor := actor.trans same.actor
    rw [if_pos actor,if_pos actor',menus_equal same actor h h']
    congr 1
    funext actions
    rw [InterfaceObserve.view_equal same actions]
  · have actor' : v ≠ other.actor := by simpa [same.actor] using actor
    simp only [actor,actor',↓reduceIte,bind_ok,bind_tc_eq]
    rw [InterfaceObserve.view_equal same]

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) (viewer : Player)
    (legacy : LegacyRegistry.Decks (playerDecks (OpeningRound.get decks))) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial xs
        let observation ← Game.observe g viewer
        .ok (g,observation)) ⦃ r =>
      (∃ initial, OpeningInvariant.Inv (OpeningRound.get decks) initial ∧
        ActivatedGlobalReplay.History initial xs r.1) ∧
      Inv (OpeningRound.get decks) r.1 ∧ ObservationSpec r.1 viewer r.2 ⦄ := by
  step with OpeningInvariant.initialized seed decks as ⟨initial,opened⟩
  step with ActivatedGlobalReplay.history (OpeningRound.get decks) initial
    (fun _ => ActivatedGlobal.opening _ _ opened legacy) xs as ⟨g,history,preserved⟩
  step with observes (OpeningRound.get decks) g preserved viewer as ⟨observation,specified⟩
  exact ⟨⟨initial,opened,history⟩,preserved,specified⟩

#print axioms observes
#print axioms noninterference
#print axioms initialized
end ActivatedGlobalObserve
