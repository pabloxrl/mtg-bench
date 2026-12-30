import SpellResourceInstruction

open Aeneas Aeneas.Std mtg_engine
namespace SpellResourceResolution
open SpellResource SpellResourcePost SpellResourceInstruction

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (hc : spell.card.val < 52)
    (hab : (Mana.facts spell.card).ability = .Spell program)
    (h : SpellProgram.Executed g after spell program first second failed)
    (fresh : InteractionIdentity.Fresh g) (positive : Nonnegative g) :
    Growth g after (credit spell.card) := by
  have shape := SpellRegistry.program_shape spell.card hc program hab
  have amount := registry_charge spell.card hc program hab
  unfold SpellProgram.Executed at h
  split_ifs at h
  · obtain ⟨middle,failedHead,head,tail⟩ := h
    simp only [shape.1] at tail
    rw [tail.1,← amount]
    exact instruction g middle spell program.first first second failedHead shape.2 head fresh positive
  · rw [h.1]
    exact weaken g g 0 _ (unchanged g positive) (Nat.zero_le _)

theorem complete (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (hc : spell.card.val < 52)
    (hab : (Mana.facts spell.card).ability = .Spell program)
    (he : SpellProgram.Executed g after spell program first second failed)
    (hp : SpellPost.Post after spell pruned) (hr : r = SpellProgram.finish pruned spell.controller failed)
    (fresh : InteractionIdentity.Fresh g) (budget : Budget g) : Budget r := by
  have effects := executed g after spell program first second failed hc hab he fresh budget.nonnegative
  have post := SpellResourcePost.post after pruned spell hp effects.nonnegative
  have grave := post_credit after pruned spell hp
  have bp := budget.power
  have bt := budget.toughness
  have ep := effects.power
  have et := effects.toughness
  have eg := effects.grave
  have pp := post.power
  have pt := post.toughness
  have bounded : Budget pruned := ⟨post.nonnegative,by omega,by omega⟩
  rw [hr]
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨bounded.nonnegative,bounded.power,bounded.toughness⟩

/-- The selected program consumes only its own physical-card stat credit.
    Initialization, unique object identity and conserved inventory discharge
    the actual extracted resolver's arithmetic/composition requirements. -/
@[step] theorem program (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g)
    (allocation : InteractionObjectBudget.Budget g) (fresh : InteractionIdentity.Fresh g)
    (budget : Budget g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (program : spells.Program) (hab : (Mana.facts spell.card).ability = .Spell program)
    (hc : spell.card.val < 52) (counters : SpellCounterBound.Bounded 320 g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [stack]; simp
  have temp := bounded decks g inventory budget
  have wide : SpellTemporaryBounds.Bounded 320 g := by
    intro i p hp
    have bound := temp i p hp
    simp only [SpellTemporaryBounds.Stats] at bound ⊢
    omega
  have domain := SpellDomain.popped_composition decks g inventory allocation fresh rest spell stack
    wide counters cards combat blockers program hc hab
  rw [SpellProgram.dispatch _ spell program ordinary hc hab]
  apply WP.spec_mono (SpellPost.resolve _ spell program ordinary domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,he,hp,hr⟩
  exact complete (InteractionStack.popped g rest) after pruned r spell program _ _ failed hc hab he hp hr
    ⟨fresh.below,fresh.unique⟩ ⟨budget.nonnegative,budget.power,budget.toughness⟩

#print axioms program
#print axioms complete
end SpellResourceResolution
