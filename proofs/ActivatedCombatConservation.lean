import ActivatedAdvanceDamage

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatConservation

theorem seat_cards (g r : Game) (effect : AdvancedResolve.Effect g r) (player : Player) :
    (InteractionInventory.seatCards (AdvancedResolve.seatAt r player)).Perm
      (InteractionInventory.seatCards (AdvancedResolve.seatAt g player)) := by
  have permutation := AdvancedEffectFacts.cards effect player
  apply (List.map_perm_map_iff (fun (a b : cards.Card) h => UScalar.eq_of_val_eq h)).mp
  simpa only [InteractionInventory.seatCards,TwoDeck.allCards,TwoDeck.seat,
    List.map_append,List.map_map,Function.comp_def,TwoDeck.permanent] using permutation

theorem inventory (decks : Player → cards.Deck) (g r : Game)
    (conserved : ActivatedInventory.Conserved decks g) (effect : AdvancedResolve.Effect g r) :
    ActivatedInventory.Conserved decks r := by
  have stack : r.stack = g.stack := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,state⟩ := effect
    rw [state]
  have permutation := ActivatedConservation.seats_conserve g r stack (seat_cards g r effect)
  exact fun player => (permutation player).trans (conserved player)

theorem identities (g r : Game) (fresh : InteractionIdentity.Fresh g)
    (effect : AdvancedResolve.Effect g r) : InteractionIdentity.Fresh r := by
  have one := AdvancedEffectFacts.ids effect .One
  have two := AdvancedEffectFacts.ids effect .Two
  have sub : (InteractionIdentity.ids r).Sublist (InteractionIdentity.ids g) := one.append two
  have next : r.next_id = g.next_id := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,state⟩ := effect
    rw [state]
  exact ⟨fun id member => by rw [next]; exact fresh.below id (sub.subset member),fresh.unique.sublist sub⟩

theorem allocation (g r : Game) (budget : InteractionObjectBudget.Budget g)
    (effect : AdvancedResolve.Effect g r) : InteractionObjectBudget.Budget r := by
  have one := AdvancedPreservation.effect_capacity effect .One
  have two := AdvancedPreservation.effect_capacity effect .Two
  have next : r.next_id = g.next_id := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,state⟩ := effect
    rw [state]
  simp only [AdvancedResolve.seatAt,TwoDeck.atPlayer,TwoDeck.player] at one two
  simp only [InteractionObjectBudget.Budget,InteractionObjectBudget.used,next] at budget ⊢
  omega

#print axioms allocation
#print axioms seat_cards
#print axioms inventory
#print axioms identities
end ActivatedCombatConservation
