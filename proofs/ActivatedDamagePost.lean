import ActivatedDamageEffects

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamagePost

/-- Appending the physical spell to its graveyard does not change either board. -/
theorem seated_board (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) (i : Fin 2) :
    (SpellPost.seated g spell grave).val[i.val].board = g.seats.val[i.val].board := by
  fin_cases i <;> cases controller : spell.controller <;>
    simp [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,controller,Array.set_val_eq]

theorem bounds (g pruned : Game) (spell : StackSpell) (post : SpellPost.Post g spell pruned)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (temporary : SpellTemporaryBounds.Bounded 320 g) (lands : ActivatedDamageBound.LandsZero g) (counters : SpellCounterBound.Bounded 0 g) :
    ActivatedBoardFrames.Bounded pruned := by
  have temp := SpellTemporaryBounds.post 320 g pruned spell post temporary
  obtain ⟨grave,s0,s1,hgrave,h0,h1,frame,combat⟩ := post
  let added : Game := {g with seats := SpellPost.seated g spell grave}
  have ability : ActivatedPost.Post added pruned := ⟨s0,s1,h0,h1,frame,combat⟩
  have addedCards : ∀ i : Fin 2, ∀ p ∈ added.seats.val[i.val].board.val, p.card.val < 52 := by
    intro i
    simpa only [added,seated_board] using cards i
  have addedTemp : SpellTemporaryBounds.Bounded 320 added := by
    intro i
    simpa only [added,seated_board] using temporary i
  have addedLands : ActivatedDamageBound.LandsZero added := by
    intro i
    simpa only [added,seated_board] using lands i
  have addedCounters : SpellCounterBound.Bounded 0 added := by
    intro i
    simpa only [added,seated_board] using counters i
  have damage := ActivatedDamageBound.post added pruned ability addedCards addedTemp addedLands addedCounters
  have land := ActivatedDamageBound.post_lands added pruned ability addedLands
  exact fun i p hp => ⟨temp i p hp,damage i p hp,land i p hp⟩

#print axioms bounds
end ActivatedDamagePost
