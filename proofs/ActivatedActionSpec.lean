import ActivatedPriorityEffect
import OpeningExact

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedActionSpec
open DeploymentAPI OpeningActions

/-- Independent stage effects assembled into one exhaustive action relation.
No extracted transition is invoked by this specification. -/
def Effect (g : Game) (a : Action) (after : Game) : Prop :=
  match a with
  | .PlaceTrigger _ _ | .RemoveUnplaceableTrigger _ => False
  | .Keep => OpeningTransition.DeclarationEffect g false after ∧ OpeningExact.DeclarationRandomExact g false after
  | .Mulligan => OpeningTransition.DeclarationEffect g true after ∧ OpeningExact.DeclarationRandomExact g true after
  | .Bottom i => OpeningTransition.BottomEffect g i after
  | .PlayLand i => DeploymentAPI.Effect g i true [] after
  | .CastPaid i payment => ActivatedPriorityEffect.Cast g i payment .None after
  | .CastTargeted i payment targets => ActivatedPriorityEffect.Cast g i payment targets after
  | .Activate id payment targets => ActivatedAnnounceEffect.Effect g id payment targets after
  | .ActivateMana id => InteractionManaInvariant.Effect g id after
  | .Pass => ActivatedPassEffect.Effect g after
  | .Attack id => ∃ (n : Usize) (p : Permanent) (board : alloc.vec.Vec Permanent) (combat : alloc.vec.Vec Combat),
      n.val < (seat g).board.val.length ∧ (seat g).board.val[n.val]? = some p ∧ p.id = id ∧
      board.val = (seat g).board.val.set n.val {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance} ∧
      combat.val = g.combat.val ++ [CombatAPI.newCombat id] ∧
      after = {g with seats := g.seats.set (OpeningTransition.actorIndex g.actor) {seat g with board}, combat}
  | .FinishAttacks => after = InteractionCombatAdvance.opened g .AfterAttackers
  | .Block blocker attacker => ∃ (n : Usize) (c : Combat) (blockers : alloc.vec.Vec U8)
      (assigned : alloc.vec.Vec U16) (combat : alloc.vec.Vec Combat),
      n.val < g.combat.val.length ∧ g.combat.val[n.val]? = some c ∧ c.attacker = attacker ∧
      blockers.val = c.blockers.val ++ [blocker] ∧ assigned.val = c.assigned.val ++ [0#u16] ∧
      combat.val = g.combat.val.set n.val {c with blockers, assigned, blocked := true} ∧
      after = {g with combat}
  | .FinishBlocks => after = InteractionCombatAdvance.opened g .AfterBlockers
  | .Assign attacker blocker => ∃ (i k : Usize) (c : Combat) (v : U16),
      g.combat.val[i.val]? = some c ∧ c.attacker = attacker ∧
      c.blockers.val[k.val]? = some blocker ∧ k.val < c.assigned.val.length ∧
      v.val = c.assigned.val[k.val]!.val + 1 ∧
      InteractionCombatAdvance.Transition
        (AdvancedAllocationDomain.allocate g i c (c.assigned.set k v) c.assigned_player) after
  | .AssignPlayer attacker => ∃ (i : Usize) (c : Combat) (v : U16),
      g.combat.val[i.val]? = some c ∧ c.attacker = attacker ∧
      AdvancedTrample.permitted g c = true ∧ v.val = c.assigned_player.val + 1 ∧
      InteractionCombatAdvance.Transition (AdvancedAllocationDomain.allocate g i c c.assigned v) after
  | .Discard i => ∃ hand graveyard, hand.val = (seat g).hand.val.eraseIdx i.val ∧
      graveyard.val = (seat g).graveyard.val ++ [(seat g).hand.val[i.val]!] ∧
      TurnCleanup.Effect (TurnAPI.discarded g hand graveyard) after
  | .Concede => after = {g with outcome := some {winner := Foundation.other g.actor, reason := .Concession}}


end ActivatedActionSpec
