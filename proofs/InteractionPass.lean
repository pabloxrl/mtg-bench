import InteractionCasting

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPass
open OpeningTransition OpeningActions InteractionPriority

theorem waiting (g : Game) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = false) :
    Game.apply g g.actor .Pass = .ok (.Ok (),
      {g with actor := other g.actor, priority := {g.priority with holder := other g.actor, passed := true}}) := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact,
    alloc.vec.Vec.is_empty, pass_refines]
  have he : same g.actor g.priority.holder = true := by rw [hh]; cases g.actor <;> rfl
  simp only [InteractionPriority.pass, he, hp, ↓reduceIte, bind_ok, holder_refines]
  simp [hh]

@[step] theorem resolves (g : Game) (actions : alloc.vec.Vec Action) (Q : Game → Prop)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : 0 < g.stack.length)
    (hr : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell {g with stack := rest, priority := {g.priority with holder := g.priority.active, passed := false}}
        spell ⦃ r => Q r ⦄) :
    Game.apply g g.actor .Pass ⦃ r =>
      r.1 = .Ok () ∧ ∃ resolved, Q resolved ∧ r.2 = {resolved with actor := resolved.active} ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact,
    alloc.vec.Vec.is_empty, pass_refines]
  have he : same g.actor g.priority.holder = true := by rw [hh]; cases g.actor <;> rfl
  have hn : g.stack.length ≠ 0 := by omega
  simp only [InteractionPriority.pass, he, hp, ↓reduceIte]
  simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  step with stack_pop_last g.stack hs as ⟨popped, rest, spell, hspell, hrest⟩
  simp only [hspell, core.option.Option.unwrap, Result.ofOption, bind_ok]
  have hresolve := hr rest spell hrest
  simp only [ho] at hresolve
  step with hresolve as ⟨resolved, hresolved⟩
  exact ⟨resolved, hresolved, rfl⟩

/-- An empty-stack second pass empties both pools before advancing the window. -/
@[step] theorem advances (g : Game) (actions : alloc.vec.Vec Action) (Q : Game → Prop)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : g.stack.length = 0)
    (hr : ∀ pool : interaction.ManaPool,
      InteractionMana.amounts pool = List.replicate 6 0 →
      Game.advance_priority_window {g with actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active, passed := false}}
        ⦃ r => Q r ⦄) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Q r.2 ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact,
    alloc.vec.Vec.is_empty, pass_refines]
  have he : same g.actor g.priority.holder = true := by rw [hh]; cases g.actor <;> rfl
  simp only [InteractionPriority.pass, he, hp, hs, decide_true, ↓reduceIte]
  step with InteractionMana.empty_refines as ⟨pool, hpool⟩
  have hadvance := hr pool hpool
  simp only [ho] at hadvance
  step with hadvance as ⟨advanced, hadvanced⟩
  exact hadvanced

end InteractionPass
