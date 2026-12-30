import ActivatedOrdinaryResources

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedOrdinaryStructure

/-- Resolving one ordinary spell consumes one reserved physical stack card;
    ability snapshots contribute no cards to either player's inventory. -/
theorem allocation (decks : Player → cards.Deck) (g r : Game)
    (before : ActivatedInventory.Conserved decks g) (after : ActivatedInventory.Conserved decks r)
    (budget : InteractionObjectBudget.Budget g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (frame : SpellAllocation.Retained (InteractionStack.popped g rest) r ∧
      r.next_id = g.next_id ∧ r.stack = rest) : InteractionObjectBudget.Budget r := by
  have old0 := ActivatedInventory.seat_total decks g before .One
  have old1 := ActivatedInventory.seat_total decks g before .Two
  have new0 := ActivatedInventory.seat_total decks r after .One
  have new1 := ActivatedInventory.seat_total decks r after .Two
  have rem0 := frame.1 0
  have rem1 := frame.1 1
  rw [frame.2.2] at new0 new1
  rw [stack] at old0 old1
  simp only [SpellAllocation.remaining,InteractionStack.popped] at rem0 rem1
  simp only [TwoDeck.atPlayer,TwoDeck.player] at old0 old1 new0 new1
  unfold InteractionObjectBudget.Budget InteractionObjectBudget.used at budget ⊢
  rw [frame.2.1]
  cases controller : spell.controller <;>
    simp [ActivatedInventory.stackCards,List.filter_append,List.map_append,ordinary,controller,alloc.vec.Vec.length] at old0 old1 new0 new1 rem0 rem1 budget ⊢
  all_goals omega

theorem priority (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (execution : SpellProgram.Executed g after spell program first second failed)
    (cleaned : SpellPost.Post after spell pruned)
    (state : r = SpellProgram.finish pruned spell.controller failed) :
    r.priority = g.priority ∧ r.active = g.active := by
  have frame := (SpellConservation.executed g after spell program first second failed execution).1
  obtain ⟨grave,s0,s1,_,_,_,prunedFrame,_⟩ := cleaned
  have priority : pruned.priority = g.priority := by
    rw [prunedFrame]
    change after.priority = g.priority
    rw [frame]
  have active : pruned.active = g.active := by
    rw [prunedFrame]
    change after.active = g.active
    rw [frame]
  rw [state]
  simp only [SpellProgram.finish]
  split <;> exact ⟨priority,active⟩

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (program : spells.Program) (definition : (Mana.facts spell.card).ability = .Spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      ActivatedInventory.Conserved decks r ∧ InteractionIdentity.Fresh r ∧
      InteractionObjectBudget.Budget r ∧ ActivatedPayload.Supported r.stack.val ∧
      r.priority = (InteractionStack.popped g rest).priority ∧ r.active = g.active ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
  have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack ordinary combat blockers
  have composition := SpellDomain.composition _ spell program registered definition boundary
  have inventory := ActivatedSpellConservation.preserves decks g domain.structural.inventory rest spell ordinary stack program definition domain.plain.1 domain.structural.legacy composition
  rw [SpellProgram.dispatch _ spell program ordinary registered definition] at inventory ⊢
  apply WP.spec_mono (WP.spec_and inventory
    (SpellPost.resolve _ spell program ordinary composition.targets composition.head composition.next composition.post))
  rintro r ⟨conserved,after,failed,pruned,execution,cleaned,state⟩
  have frame := SpellAllocation.resolution (InteractionStack.popped g rest) after pruned r spell program _ _ failed execution (SpellNoAllocation.ordinary spell.card registered program definition) cleaned state
  have objects := SpellObjects.resolution (InteractionStack.popped g rest) after pruned r spell program _ _ failed execution (SpellNoAllocation.ordinary spell.card registered program definition) cleaned state
  have identities := ActivatedResolutionInvariant.identities (InteractionStack.popped g rest) r
    ⟨domain.structural.identities.below,domain.structural.identities.unique⟩ frame.2.1 objects
  refine ⟨conserved,identities,allocation decks g r domain.structural.inventory conserved domain.structural.allocation rest spell ordinary stack frame,?_,?_⟩
  · rw [frame.2.2]
    exact ActivatedPayload.popped rest.val spell (stack ▸ domain.structural.payload)
  · exact priority (InteractionStack.popped g rest) after pruned r spell program _ _ failed execution cleaned state

#print axioms allocation
#print axioms priority
#print axioms resolves
end ActivatedOrdinaryStructure
