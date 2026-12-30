import generated.MtgEngine

open Aeneas Aeneas.Std mtg_engine
namespace SharedClones

/-- Copying a typed token definition preserves its complete identity. -/
@[step] theorem token (definition : tokens.Definition) :
    tokens.Definition.Insts.CoreCloneClone.clone definition ⦃ r => r = definition ⦄ := by
  simp [tokens.Definition.Insts.CoreCloneClone.clone]

/-- Copying a captured event preserves ownership, source and payload verbatim. -/
@[step] theorem captured (event : triggers.Captured) :
    triggers.Captured.Insts.CoreCloneClone.clone event ⦃ r => r = event ⦄ := by
  simp [triggers.Captured.Insts.CoreCloneClone.clone]

#print axioms token
#print axioms captured
end SharedClones
