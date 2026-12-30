import InteractionObjectBudget
import InteractionDamageInventory
import SpellAllocation

open Aeneas Aeneas.Std mtg_engine
namespace InteractionDamageBudget
open InteractionInventory InteractionObjectBudget

/-- The used-card count can be recovered from the conserved inventory together
    with the untouched hand/library and remaining stack counts. -/
theorem total (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g) :
    g.seats[0].hand.length + g.seats[0].library.length +
    g.seats[1].hand.length + g.seats[1].library.length + used g + g.stack.length = 80 := by
  have one := seat_total decks g h .One
  have two := seat_total decks g h .Two
  have partition := stack_partition g.stack.val
  simp [TwoDeck.atPlayer, TwoDeck.player, used] at one two ⊢
  omega

theorem resolution_budget (decks : Player → cards.Deck) (g r : Game)
    (h : Conserved decks g) (hr : Conserved decks r) (budget : Budget g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (hs : g.stack.val = rest.val ++ [spell])
    (frame : InteractionDamageInventory.ResolutionFrame (InteractionStack.popped g rest) r) :
    Budget r := by
  have old := total decks g h
  have new := total decks r hr
  have h0 := frame.2.2.1 .One
  have h1 := frame.2.2.1 .Two
  have stack := frame.2.1
  have next := frame.1
  have len := congrArg List.length hs
  simp [InteractionStack.popped, TwoDeck.atPlayer, TwoDeck.player] at h0 h1 stack next
  simp at old new
  rw [h0.1, h0.2, h1.1, h1.2, stack] at new
  unfold Budget at *
  rw [next]
  simp only [List.length_append, List.length_singleton] at len
  omega

/-- A resolved damage spell consumes its stack card into graveyard. Removal of
    lethal creatures only redistributes used cards, so allocation capacity is
    preserved even for all-illegal or partially legal targets. -/
@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g) (physical : SpellPhysical.Physical g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hs : g.stack.val = rest.val ++ [spell]) (first second : U16)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (hd : InteractionEffects.Ready g (first.val + second.val))
    (hcs : g.combat.length ≤ 40) (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget r ⦄ := by
  apply WP.spec_mono (InteractionDamageInventory.preserves_full decks g h physical rest spell ordinary hs first second hab hd hcs hblocks)
  intro r hr
  exact resolution_budget decks g r h hr.1 budget rest spell hs hr.2

@[step] theorem resolver (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g) (physical : SpellPhysical.Physical g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hs : g.stack.val = rest.val ++ [spell])
    (hd : ∀ a b, (Mana.facts spell.card).ability = .Damage a b → InteractionEffects.Ready g (a.val + b.val))
    (hcs : g.combat.length ≤ 40) (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (room : g.triggers.pending.length < Usize.max)
    (nonalloc : ∀ program, (Mana.facts spell.card).ability = .Spell program → SpellNoAllocation.Program program)
    (programs : ∀ program, (Mana.facts spell.card).ability = .Spell program →
      SpellPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget r ⦄ := by
  classical
  by_cases damage : ∃ a b, (Mana.facts spell.card).ability = .Damage a b
  · obtain ⟨a, b, hab⟩ := damage
    exact preserves decks g h budget physical rest spell ordinary hs a b hab (hd a b hab) hcs hblocks
  · by_cases typed : ∃ program, (Mana.facts spell.card).ability = .Spell program
    · obtain ⟨program,hab⟩ := typed
      exact SpellAllocation.preserves decks g h budget rest spell ordinary hs program hab (nonalloc program hab) physical (programs program hab)
    · apply InteractionObjectBudget.creature decks g h budget rest spell ordinary hs _ _ room
      · intro a b hab
        exact damage ⟨a,b,hab⟩
      · intro program hab
        exact typed ⟨program,hab⟩

@[step] theorem resolving_pass (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g) (physical : SpellPhysical.Physical g) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : 0 < g.stack.length)
    (ordinary : ∀ spell ∈ g.stack.val, spell.ability = none)
    (hd : ∀ spell ∈ g.stack.val, ∀ a b, (Mana.facts spell.card).ability = .Damage a b →
      InteractionEffects.Ready g (a.val + b.val))
    (hcs : g.combat.length ≤ 40) (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (room : g.triggers.pending.length < Usize.max)
    (nonalloc : ∀ spell ∈ g.stack.val, ∀ program, (Mana.facts spell.card).ability = .Spell program → SpellNoAllocation.Program program)
    (programs : ∀ rest spell, rest.val ++ [spell] = g.stack.val → ∀ program,
      (Mana.facts spell.card).ability = .Spell program →
        SpellPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Budget r.2 ⦄ := by
  have resolve : ∀ rest spell, rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget r ⦄ := by
    intro rest spell he
    have mem : spell ∈ g.stack.val := by rw [← he]; simp
    exact resolver decks g h budget physical rest spell (ordinary spell mem) he.symm (hd spell mem) hcs hblocks room (nonalloc spell mem) (programs rest spell he)
  exact InteractionPass.resolves_actor_stable g actions Budget ho hmenu hm hh hp hs resolve
    (fun _ _ h => h)

end InteractionDamageBudget
