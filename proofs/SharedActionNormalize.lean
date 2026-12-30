import SharedPass

open Aeneas Aeneas.Std mtg_engine
namespace SharedActionNormalize

/-- The common action epilogue keeps the returned actor unless a live captured
batch has an owner. In particular terminal states are not rewritten. -/
noncomputable def state (g : Game) : Game :=
  {g with actor := if g.outcome.isNone then (TriggerOrder.owner g.triggers).getD g.actor else g.actor}

@[step] theorem applies (g : Game) :
    (if g.outcome.isNone then (do
      let actor ← triggers.Batch.actor g.triggers
      match actor with
      | none => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),g)
      | some player => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),{g with actor := player}))
    else .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),g))
      ⦃ r => r.1 = .Ok () ∧ r.2 = state g ⦄ := by
  by_cases live : g.outcome.isNone = true
  · simp only [live,↓reduceIte]
    step with TriggerOrder.actor g.triggers as ⟨actor,model⟩
    cases actor with
    | none => simp [state,live,← model]
    | some player => simp [state,live,← model]
  · simp [state,live]

 theorem active (g : Game) (actor : g.actor = g.active) : state g = SharedPass.normalized g := by
  simp only [state,SharedPass.normalized,actor]

#print axioms applies
end SharedActionNormalize
