import ActivatedInvariant

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedOrdinaryBoundary

/-- A spell card occupies physical inventory even when ability snapshots are
    interleaved before or after it on the same stack. -/
theorem stack_contains (g : Game) (spell : StackSpell) (member : spell ∈ g.stack.val)
    (ordinary : spell.ability = none) :
    spell.card ∈ ActivatedInventory.stackCards g.stack.val spell.controller := by
  simp only [ActivatedInventory.stackCards,List.mem_map]
  refine ⟨spell,?_,rfl⟩
  simp [List.mem_filter,ordinary,member]

theorem reserved (decks : Player → cards.Deck) (g : Game) (spell : StackSpell)
    (inventory : ActivatedInventory.Conserved decks g) (member : spell ∈ g.stack.val)
    (ordinary : spell.ability = none) :
    let seat := TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)
    seat.hand.length + seat.library.length + seat.graveyard.length + seat.board.length < 40 := by
  have total := ActivatedInventory.seat_total decks g inventory spell.controller
  have nonempty := List.length_pos_of_mem (stack_contains g spell member ordinary)
  dsimp only
  omega

theorem registered (decks : Player → cards.Deck) (g : Game) (spell : StackSpell)
    (inventory : ActivatedInventory.Conserved decks g) (member : spell ∈ g.stack.val)
    (ordinary : spell.ability = none) (legacy : LegacyRegistry.Decks decks) : spell.card.val < 52 := by
  apply ActivatedInventory.supported_legacy decks g inventory legacy spell.controller
  exact List.mem_append_right _ (stack_contains g spell member ordinary)

theorem popped (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell]) (ordinary : spell.ability = none)
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    SpellDomain.Boundary (InteractionStack.popped g rest) spell := by
  have bounds := (ActivatedBoardFrames.components g domain.bounds).1
  have common := ActivatedDomain.popped decks g domain.structural.inventory domain.structural.allocation
    domain.structural.identities rest spell stack bounds
      (fun i p hp => by have h := domain.plain.2 i p hp; omega) (by
        intro i p hp
        have card := ActivatedInventory.supported_legacy decks g domain.structural.inventory domain.structural.legacy
          (if i.val = 0 then Player.One else Player.Two) p.card
        apply card
        fin_cases i <;> simp [ActivatedInventory.inventory,InteractionInventory.seatCards,TwoDeck.atPlayer,TwoDeck.player]
        all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))) combat blockers
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  refine ⟨common.zones,?_,common.cards,common.identities,common.capacity,common.temporary,common.counters,common.combat,common.blockers⟩
  exact reserved decks g spell domain.structural.inventory member ordinary

/-- A pending physical spell reserves the next object slot if it resolves as a
    permanent. Ability snapshots never consume that reservation. -/
theorem fresh_slot (decks : Player → cards.Deck) (g : Game) (spell : StackSpell)
    (inventory : ActivatedInventory.Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (member : spell ∈ g.stack.val) (ordinary : spell.ability = none) : g.next_id.val < 80 := by
  have one := ActivatedInventory.seat_total decks g inventory .One
  have two := ActivatedInventory.seat_total decks g inventory .Two
  have slot := reserved decks g spell inventory member ordinary
  cases controller : spell.controller <;>
    simp [TwoDeck.atPlayer,TwoDeck.player,InteractionObjectBudget.Budget,InteractionObjectBudget.used,controller] at one two budget slot
  all_goals omega

#print axioms stack_contains
#print axioms reserved
#print axioms registered
#print axioms popped
#print axioms fresh_slot
end ActivatedOrdinaryBoundary
