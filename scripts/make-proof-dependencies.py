"""Generate an audit program that inspects Lean-checked proof values.

The report is data extracted from compiled theorem terms, not generated proof
statements. Neither ordinary specification definitions nor generated function
bodies are traversed. Thus a source-level call graph cannot masquerade as proof.
"""
import json
import re
from pathlib import Path

registry = json.loads(Path('proofs/coverage.json').read_text())
modules = sorted(p.stem for p in Path('proofs').glob('*.lean'))
generated = sorted({d for s in registry['symbols'] for d in s['generated']})
roots = registry['contextual_roots']
assert all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*', n) for n in roots)
imports = '\n'.join('import ' + m for m in modules)
code = r'''
open Lean
set_option maxRecDepth 10000
set_option maxHeartbeats 0
run_meta do
  let env ← getEnv
  let modules : Array String := MODULES
  let generated : Array String := GENERATED
  let mut reports : List (String × Json) := []
  for root in ROOTS do
    let mut pending : List (Name × List Name) := [(root, [])]
    let mut seen : NameHashSet := {}
    let mut found : List (String × Json) := []
    while !pending.isEmpty do
      let (declName, path) := pending.head!
      pending := pending.tail!
      if seen.contains declName then continue
      seen := seen.insert declName
      let path := path ++ [declName]
      if generated.contains declName.toString then
        found := (declName.toString, Json.arr (path.toArray.map (Json.str ∘ Name.toString))) :: found
        continue
      let some info := env.find? declName | continue
      let some idx := env.getModuleIdxFor? declName | continue
      if !modules.contains env.header.moduleNames[idx.toNat]!.toString then continue
      -- Traverse theorem terms and proposition-valued proof auxiliaries only.
      -- In particular, do NOT traverse any Game → Prop specification or any
      -- generated Result-valued implementation, even if it is reducible.
      if !info.isTheorem && !(← Meta.isProp info.type) then continue
      pending := (info.type.getUsedConstants.toList.map (·, path)) ++ pending
      if let some value := info.value? (allowOpaque := true) then
        pending := (value.getUsedConstants.toList.map (·, path)) ++ pending
    reports := (root.toString, Json.mkObj found) :: reports
  IO.FS.writeFile OUTPUT (Json.mkObj reports).pretty
'''
code = code.replace('MODULES', '#' + json.dumps(modules))
code = code.replace('GENERATED', '#' + json.dumps(generated))
code = code.replace('OUTPUT', json.dumps(str(Path('.nv-evidence/proof-dependencies.raw.json').resolve())))
code = code.replace('ROOTS', '[' + ', '.join('``' + n for n in roots) + ']')
Path('.nv-evidence').mkdir(exist_ok=True)
Path('.nv-evidence/ProofDependencies.lean').write_text(imports + '\n' + code)
