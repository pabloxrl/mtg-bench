import ActivatedDamageEntry

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatArithmetic

 theorem temporary (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (player : Player)
    (p : Permanent) (member : p ∈ (AdvancedSurvivors.board g player).val) :
    SpellTemporaryBounds.Stats 18 p := by
  have bounds := ActivatedResource.bounded decks g domain.combat.turn.state.core.structural.inventory
    domain.combat.turn.state.core.resource
  cases player
  · exact bounds 0 p member
  · exact bounds 1 p member

theorem accumulation (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) : AdvancedAccumulate.Domain g := by
  have inventory := domain.combat.turn.state.core.structural.inventory
  have fresh := domain.combat.turn.state.core.structural.identities
  have cards := ActivatedAttack.board_cards decks g inventory domain.combat.turn.state.core.structural.legacy
  refine ⟨ActivatedAttack.board_bound decks g inventory,
    InteractionIdentity.board_unique g fresh,cards,?_,?_,?_,?_⟩
  · intro player p member
    have bound := AdvancedAccumulate.power_bound p.card (cards player p member)
    have stats := temporary decks g domain player p member
    simp only [SpellTemporaryBounds.Stats] at stats
    omega
  · intro player p member
    have capacity := ActivatedBudget.capacity decks g inventory domain.combat.turn.state.core.structural.allocation
    have mem : p.id.val ∈ InteractionIdentity.ids g := by
      cases player <;> simp only [InteractionIdentity.ids,List.mem_append]
      · exact Or.inl (List.mem_map.mpr ⟨p,member,rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨p,member,rfl⟩)
    have below := fresh.below p.id.val mem
    omega
  · intro player p hp
    cases player
    · exact domain.combat.turn.state.core.plain.1 0 p hp
    · exact domain.combat.turn.state.core.plain.1 1 p hp
  · intro player p hp
    cases player
    · exact Nat.eq_zero_of_le_zero (domain.combat.turn.state.core.plain.2 0 p hp)
    · exact Nat.eq_zero_of_le_zero (domain.combat.turn.state.core.plain.2 1 p hp)

theorem graveyards (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (player : Player) :
    (AdvancedResolve.seatAt g player).graveyard.length ≤ 40 := by
  have total := ActivatedInventory.seat_total decks g domain.combat.turn.state.core.structural.inventory player
  change (TwoDeck.atPlayer g.seats (TwoDeck.player player)).graveyard.length ≤ 40
  omega

theorem toughness (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (player : Player)
    (p : Permanent) (member : p ∈ (AdvancedSurvivors.board g player).val) :
    (Mana.facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767 := by
  have cards := ActivatedAttack.board_cards decks g domain.combat.turn.state.core.structural.inventory domain.combat.turn.state.core.structural.legacy player p member
  have stats := temporary decks g domain player p member
  have bound := SpellRegistry.base_toughness p.card cards
  simp only [SpellTemporaryBounds.Stats] at stats
  omega

#print axioms toughness
#print axioms temporary
#print axioms accumulation
#print axioms graveyards
end ActivatedCombatArithmetic
