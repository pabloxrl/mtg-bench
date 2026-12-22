import InteractionResolver
import InteractionPass

open Aeneas Aeneas.Std mtg_engine

namespace InteractionStack

def popped (g : Game) (rest : alloc.vec.Vec StackSpell) : Game :=
  {g with stack := rest, priority := {g.priority with holder := g.priority.active, passed := false}}

/-- Actual second-pass composition: the checked LIFO pop feeds the checked
    creature/damage resolver, then decision ownership returns to the active
    player. Every premise describes the input game or its existing spells. -/
@[step] theorem resolves (g : Game) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : 0 < g.stack.length)
    (ordinary : ∀ spell ∈ g.stack.val, spell.ability = none)
    (hc : ∀ spell ∈ g.stack.val, spell.card.val < 37)
    (hd : ∀ spell ∈ g.stack.val, ∀ first second,
      (Mana.facts spell.card).ability = .Damage first second →
      InteractionEffects.Ready g (first.val + second.val))
    (hg : ∀ i : Fin 2, g.seats[i.val].graveyard.length < 40)
    (hb : ∀ player, (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.length < Usize.max)
    (hi : g.next_id.val < 255)
    (hcs : g.combat.length ≤ 40)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧
      ∃ resolved rest spell, rest.val ++ [spell] = g.stack.val ∧
        InteractionResolver.ResultSpec (popped g rest) spell resolved ∧
        r.2 = {resolved with actor := resolved.active} ⦄ := by
  let Q : Game → Prop := fun resolved => ∃ rest spell,
    rest.val ++ [spell] = g.stack.val ∧
      InteractionResolver.ResultSpec (popped g rest) spell resolved
  have resolver : ∀ rest spell, rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (popped g rest) spell ⦃ r => Q r ⦄ := by
    intro rest spell he
    have mem : spell ∈ g.stack.val := by rw [← he]; simp
    step with InteractionResolver.resolves (popped g rest) spell (ordinary spell mem) (hc spell mem)
      (hd spell mem) hg (hb spell.controller) hi hcs hblocks as ⟨r, hr⟩
    exact ⟨rest, spell, he, hr⟩
  have checked := InteractionPass.resolves g actions Q ho hmenu hm hh hp hs resolver
  apply WP.spec_mono checked
  intro r h
  obtain ⟨hok, resolved, hq, hr⟩ := h
  obtain ⟨rest, spell, he, hspec⟩ := hq
  exact ⟨hok, resolved, rest, spell, he, hspec, hr⟩

end InteractionStack
