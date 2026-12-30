import InteractionPass
import SharedProtocol

open Aeneas Aeneas.Std mtg_engine
namespace SharedPass
open OpeningTransition OpeningActions InteractionPriority
noncomputable section

/-- The production action boundary selects the captured trigger controller
only for live games; terminal states retain the normal return actor. -/
def normalized (g : Game) : Game :=
  {g with actor := if g.outcome.isNone then (TriggerOrder.owner g.triggers).getD g.active else g.active}

theorem protocol (g : Game) (reset : g.priority = ⟨g.active,g.active,false⟩)
    (live : g.outcome = none) : SharedProtocol.Valid (normalized g) := by
  have same : normalized g = {g with
      triggers := g.triggers,stack := g.stack,
      actor := (TriggerOrder.owner g.triggers).getD g.active,priority := ⟨g.active,g.active,false⟩} := by
    simp only [normalized,live,Option.isNone_none,↓reduceIte]
    rw [← reset]
  rw [same]
  exact SharedProtocol.placed g g.triggers g.stack

@[step] theorem resolves (g : Game) (actions : alloc.vec.Vec Action) (Q : Game → Prop)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : 0 < g.stack.length)
    (hr : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell {g with stack := rest, priority := {g.priority with holder := g.priority.active, passed := false}}
        spell ⦃ r => Q r ⦄)
    :
    Game.apply g g.actor .Pass ⦃ r =>
      r.1 = .Ok () ∧ ∃ resolved, Q resolved ∧ r.2 = normalized resolved ⦄ := by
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
      ⦃ r => r.1 = .Ok () ∧ ∃ resolved, Q resolved ∧ r.2 = normalized resolved ⦄
  by_cases live : resolved.outcome.isNone = true
  · simp only [live, ↓reduceIte]
    step with TriggerOrder.actor resolved.triggers as ⟨actor,model⟩
    cases actor with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,resolved,hresolved,by simp [normalized,live,← model]⟩
    | some player =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,resolved,hresolved,by simp [normalized,live,← model]⟩
  · simp only [live, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨True.intro,resolved,hresolved,by simp [normalized,live]⟩


#print axioms protocol
#print axioms resolves
end
end SharedPass
