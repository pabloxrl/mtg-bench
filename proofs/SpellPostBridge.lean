import SpellPost
import InteractionResolutionState
import SpellTargets

open Aeneas Aeneas.Std mtg_engine
namespace SpellPostBridge

/-- The selected catalog's typed land classification agrees exactly with the
    established effective-toughness state-based predicate. -/
theorem dead (dt : Array Bool 240#usize) (p : Permanent) (card : p.card.val < 52) :
    SpellStateBased.dead dt p = AdvancedDeaths.dead dt p := by
  rfl

theorem survivors (dt : Array Bool 240#usize) (ps : List Permanent)
    (cards : ∀ p ∈ ps, p.card.val < 52) :
    SpellStateBased.survivors dt ps = AdvancedDeaths.survivors dt ps := by
  rfl

theorem deaths (dt : Array Bool 240#usize) (ps : List Permanent)
    (cards : ∀ p ∈ ps, p.card.val < 52) :
    SpellStateBased.deaths dt ps = AdvancedDeaths.deaths dt ps := by
  rfl

theorem removed {s t : Seat} (effect : SpellPost.Removed s t)
    (cards : ∀ p ∈ s.board.val, p.card.val < 52) : InteractionResolutionState.Removed s t := by
  simpa only [SpellPost.Removed,InteractionResolutionState.Removed,survivors _ _ cards,deaths _ _ cards] using effect

theorem post {g r spell} (effect : SpellPost.Post g spell r)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52) :
    InteractionResolutionState.Post g spell r := by
  obtain ⟨grave,s0,s1,hg,h0,h1,frame,combat⟩ := effect
  have c0 : ∀ p ∈ (SpellPost.seated g spell grave).val[0].board.val, p.card.val < 52 := by
    cases controller : spell.controller <;>
      simpa [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] using cards 0
  have c1 : ∀ p ∈ (SpellPost.seated g spell grave).val[1].board.val, p.card.val < 52 := by
    cases controller : spell.controller <;>
      simpa [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] using cards 1
  exact ⟨grave,s0,s1,hg,removed h0 c0,removed h1 c1,frame,combat⟩

end SpellPostBridge
