import SharedCombatDamage
import SharedCombatParticipation
import PermanentPower

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatEvents
noncomputable section
open AdvancedEvents AdvancedSurvivors

abbrev keys (p : Permanent) : keywords.Keywords :=
  SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants

def dealt (target : Permanent) (amount : Nat) : Nat :=
  if target.token.isSome then amount else
    match (Mana.facts target.card).ability with
    | .PreventDamage _ _ => 0
    | _ => amount

@[simp] theorem dealt_value (target : Permanent) (amount : U16) :
    (InteractionCreatureDamage.dealt target amount).val = dealt target amount.val := by
  unfold InteractionCreatureDamage.dealt dealt
  split
  · rfl
  · cases (Mana.facts target.card).ability <;> simp [PreventionSemantics.dealt]

theorem dealt_bound (target : Permanent) (amount : Nat) : dealt target amount ≤ amount := by
  unfold dealt
  split
  · omega
  · cases (Mana.facts target.card).ability <;> simp

def blockerEvents (g : Game) (c : Combat) (attacker : Permanent) (j : Nat) : List Event :=
  match (board g (Foundation.other g.active)).val.find? (fun p => p.id == c.blockers.val[j]!) with
  | none => []
  | some blocker =>
    (if AdvancedParticipation.eligible g attacker then
      [.creature (index g.active) blocker.id.val (keys attacker).deathtouch (keys attacker).lifelink
        (dealt blocker (c.assigned.val[j]!).val)] else []) ++
    (if AdvancedParticipation.eligible g blocker then
      [.creature (index (Foundation.other g.active)) attacker.id.val (keys blocker).deathtouch (keys blocker).lifelink
        (dealt attacker (PermanentPower.effective blocker).toNat)] else [])

#print axioms dealt_value
end
end SharedCombatEvents
