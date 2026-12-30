import InteractionCasting
import TriggerMenu

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPass
open OpeningTransition OpeningActions InteractionPriority

theorem waiting (g : Game) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = false) :
    Game.apply g g.actor .Pass = .ok (.Ok (),
      {g with actor := other g.actor, priority := {g.priority with holder := other g.actor, passed := true}}) := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass ho hmenu hm
    (by simp [TriggerMenu.PlacementChoice])
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact,
    alloc.vec.Vec.is_empty, pass_refines]
  have he : same g.actor g.priority.holder = true := by rw [hh]; cases g.actor <;> rfl
  simp only [InteractionPriority.pass, he, hp, ↓reduceIte, bind_ok, holder_refines]
  simp [hh, TriggerPlacement.empty_actor_eq _ empty]

@[step] theorem resolves (g : Game) (actions : alloc.vec.Vec Action) (Q : Game → Prop)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : 0 < g.stack.length)
    (hr : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell {g with stack := rest, priority := {g.priority with holder := g.priority.active, passed := false}}
        spell ⦃ r => Q r ⦄)
    (stable : ∀ r, Q r → r.triggers.pending.val = []) :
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
  step with stack_pop_last g.stack hs as ⟨popped, spell, hspell, hrest⟩
  rcases popped with ⟨top,rest⟩
  dsimp only at hspell hrest ⊢
  simp only [hspell, core.option.Option.unwrap, Result.ofOption, bind_ok]
  have hresolve := hr rest spell hrest
  simp only [ho] at hresolve
  step with hresolve as ⟨resolved, hresolved⟩
  have empty := stable resolved hresolved
  simp only [TriggerPlacement.empty_actor_eq _ empty, bind_ok]
  split_ifs <;> simp only [WP.spec_ok]
  all_goals exact ⟨True.intro,resolved,hresolved,rfl⟩

/-- An empty-stack second pass empties both pools before advancing the window. -/
@[step] theorem advances (g : Game) (actions : alloc.vec.Vec Action) (Q : Game → Prop)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : g.stack.length = 0)
    (hr : ∀ pool : interaction.ManaPool,
      InteractionMana.amounts pool = List.replicate 6 0 →
      Game.advance_priority_window {g with actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active, passed := false}}
        ⦃ r => Q r ⦄)
    (stable : ∀ r, Q r → r.triggers.pending.val = []) :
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
  have empty := stable advanced hadvanced
  simp only [TriggerPlacement.empty_actor_eq _ empty, bind_ok]
  split_ifs <;> simp only [WP.spec_ok]
  all_goals exact ⟨True.intro,hadvanced⟩

@[step] theorem advances_live (g : Game) (actions : alloc.vec.Vec Action) (Q : Game → Prop)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : g.stack.length = 0)
    (hr : ∀ pool : interaction.ManaPool,
      InteractionMana.amounts pool = List.replicate 6 0 →
      Game.advance_priority_window {g with actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active, passed := false}}
        ⦃ r => Q r ⦄)
    (stable : ∀ r, Q r → r.outcome = none → r.triggers.pending.val = []) :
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
  by_cases live : advanced.outcome = none
  · have empty := stable advanced hadvanced live
    simp only [live, Option.isNone_none, ↓reduceIte,
      TriggerPlacement.empty_actor_eq _ empty, bind_ok, WP.spec_ok]
    exact ⟨True.intro,hadvanced⟩
  · have dead : advanced.outcome.isNone = false := by
      cases h : advanced.outcome <;> simp_all
    simp only [dead, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨True.intro,hadvanced⟩

/-- Actor-independent invariants survive post-resolution trigger placement. -/
@[step] theorem resolves_actor_stable (g : Game) (actions : alloc.vec.Vec Action) (Q : Game → Prop)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : 0 < g.stack.length)
    (hr : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell {g with stack := rest, priority := {g.priority with holder := g.priority.active, passed := false}}
        spell ⦃ r => Q r ⦄)
    (stable : ∀ r player, Q r → Q {r with actor := player}) :
    Game.apply g g.actor .Pass ⦃ r =>
      r.1 = .Ok () ∧ Q r.2 ⦄ := by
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
  step with stack_pop_last g.stack hs as ⟨popped, spell, hspell, hrest⟩
  rcases popped with ⟨top,rest⟩
  dsimp only at hspell hrest ⊢
  simp only [hspell, core.option.Option.unwrap, Result.ofOption, bind_ok]
  have hresolve := hr rest spell hrest
  simp only [ho] at hresolve
  step with hresolve as ⟨resolved, hresolved⟩
  change (if resolved.outcome.isNone then (do
    let actor ← triggers.Batch.actor resolved.triggers
    match actor with
    | none => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),{resolved with actor := resolved.active})
    | some player => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),{resolved with actor := player}))
    else .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),{resolved with actor := resolved.active}))
      ⦃ r => r.1 = .Ok () ∧ Q r.2 ⦄
  by_cases live : resolved.outcome.isNone = true
  · simp only [live, ↓reduceIte]
    step with TriggerPlacement.actor_total resolved.triggers as ⟨actor,_⟩
    cases actor with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,stable resolved resolved.active hresolved⟩
    | some player =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,stable resolved player hresolved⟩
  · simp only [live, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨True.intro,stable resolved resolved.active hresolved⟩

@[step] theorem advances_actor_stable (g : Game) (actions : alloc.vec.Vec Action) (Q : Game → Prop)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : g.stack.length = 0)
    (hr : ∀ pool : interaction.ManaPool,
      InteractionMana.amounts pool = List.replicate 6 0 →
      Game.advance_priority_window {g with actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active, passed := false}}
        ⦃ r => Q r ⦄)
    (stable : ∀ r player, Q r → Q {r with actor := player}) :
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
  change (if advanced.outcome.isNone then (do
    let actor ← triggers.Batch.actor advanced.triggers
    match actor with
    | none => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),advanced)
    | some player => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),{advanced with actor := player}))
    else .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),advanced))
      ⦃ r => r.1 = .Ok () ∧ Q r.2 ⦄
  by_cases live : advanced.outcome.isNone = true
  · simp only [live, ↓reduceIte]
    step with TriggerPlacement.actor_total advanced.triggers as ⟨actor,_⟩
    cases actor with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,hadvanced⟩
    | some player =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,stable advanced player hadvanced⟩
  · simp only [live, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨True.intro,hadvanced⟩

#print axioms advances_actor_stable

end InteractionPass
