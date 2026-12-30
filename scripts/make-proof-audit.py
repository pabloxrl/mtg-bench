"""Generate audit commands, not theorem statements or extracted implementations."""
import json
from pathlib import Path
registry = json.loads(Path('proofs/coverage.json').read_text())
lines = ['import TokenIdentityBridge', 'import Foundation', 'import InteractionPriority', 'import InteractionMana', 'import InteractionManaMenu', 'import InteractionActivation', 'import InteractionCasting', 'import InteractionPass', 'import InteractionBoundaries', 'import InteractionCombatAdvance', 'import InteractionCombatClock', 'import InteractionResolution', 'import InteractionDamageResolution', 'import InteractionResolutionState', 'import InteractionCreatureDamage', 'import InteractionCreatureTargets', 'import InteractionEffects', 'import InteractionDamageComplete', 'import InteractionResolver', 'import InteractionStack', 'import InteractionInvariant', 'import InteractionInventory', 'import InteractionInventoryResolution', 'import InteractionDamageInventory', 'import InteractionLand', 'import InteractionManaInventory', 'import InteractionDraw', 'import InteractionOpeningInventory', 'import InteractionCleanup', 'import InteractionDiscard', 'import InteractionObjectBudget', 'import InteractionDamageBudget', 'import InteractionIdentity', 'import InteractionSupportedBoards',   'import InteractionStateBased', 'import InteractionTargetMenu', 'import InteractionTargetPool', 'import InteractionPaymentChoices', 'import InteractionPaymentDomain', 'import InteractionPaymentConservation', 'import InteractionPaymentFilter', 'import InteractionPaymentBudget', 'import InteractionPaymentMinimum', 'import InteractionPaymentSoundness', 'import InteractionPaymentCompleteness', 'import InteractionPaymentReachability', 'import InteractionPaymentPrefix', 'import InteractionPaymentComplete', 'import InteractionPaymentSmall', 'import InteractionPaymentExact', 'import InteractionPaidCastMenu', 'import InteractionSpellCastMenu', 'import InteractionCardCastMenu', 'import InteractionCastTiming', 'import InteractionHandCastMenu', 'import InteractionGameCastMenu', 'import InteractionLandMenu', 'import InteractionMainMenu', 'import InteractionPriorityMenu', 'import InteractionComposition', 'import InteractionCastSelection', 'import InteractionCastComposition', 'import InteractionTargetLegality', 'import Refinement', 'import OpeningExact', 'import DeploymentInvariant', 'import CombatAPI', 'import CombatAllocation', 'import CombatAssign', 'import CombatConservation', 'import CombatAssignState', 'import CombatAssignInvariant', 'import CombatReach', 'import CombatAttackComplete', 'import CombatBlockComplete', 'import CombatAllocationComplete', 'import TurnBounds', 'import InterfaceIndices', 'import InterfaceObserve', 'import InterfaceReplay', 'import Composition', 'import ManaTrace', 'import Catalog', 'import Diagnostics', 'import Representation', 'import ReachableDecisions', 'import Priority', 'import ManaGame', 'import ManaHistory', 'import Substeps', 'import ManaObservation', 'import ManaView', 'import ManaDeployment', 'import ManaBisim', 'import DecisionTrace', 'import TerminalLife', 'import AttackBatch', 'import BlockBatch', 'import AllocationBatch', 'import Ruleset', 'open Lean']
# Include modules for newly registered refinements and supporting lemmas.
modules = sorted({entry['theorem'].split('.')[0]
                  for entry in registry['proofs'] + registry.get('supporting_lemmas', [])
                  if Path('proofs', entry['theorem'].split('.')[0] + '.lean').exists()})
lines = [f'import {module}' for module in modules if f'import {module}' not in lines] + lines
for proof in registry['proofs']:
    name = proof['theorem']
    lines += [f'#check {name}', f'#print axioms {name}', 'run_meta do',
              f'  let info ← getConstInfo `{name}']
    for rust in proof['rust_declarations']:
        lines += [f'  unless info.type.getUsedConstants.contains `{rust} do',
                  f'    throwError "{name}: statement does not mention {rust}"']
# Supporting lemmas remain checked and axiom-audited, but are not advertised
# as standalone refinement of a generated Rust declaration.
for lemma in registry.get('supporting_lemmas', []):
    name = lemma['theorem']
    lines += [f'#check {name}', f'#print axioms {name}']
# Audit the generated implementation too: a checked but axiomatic helper is a hole.
for name in sorted({n for s in registry['symbols'] for n in s['generated']}):
    lines.append(f'#print axioms {name}')
Path('.nv-evidence').mkdir(exist_ok=True)
Path('.nv-evidence/ProofAudit.lean').write_text('\n'.join(lines) + '\n')
