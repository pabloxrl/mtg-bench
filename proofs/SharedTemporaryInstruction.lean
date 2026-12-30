import SharedTemporaryPost
import SpellResourceInstruction
import ActivatedResourceResolution

open Aeneas Aeneas.Std mtg_engine
namespace SharedTemporaryInstruction
open SpellResource SpellResourcePost SpellResourceInstruction

def Safe : spells.Instruction → Prop
  | .Modify _ change => 0 ≤ change.power.val ∧ change.power.val ≤ 4 ∧
      0 ≤ change.toughness.val ∧ change.toughness.val ≤ 4
  | _ => True

theorem damage (g after : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount after) (positive : Nonnegative g) : Growth g after 0 := by
  apply SharedTemporaryFrames.zeros g after 0 positive
  · apply List.Perm.of_eq
    simp only [List.replicate_zero,List.append_nil]
    cases target with
    | Player player =>
      obtain ⟨life,hl,rfl⟩ := effect
      cases player <;> simp [objects,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
    | Creature id =>
      simp only [SpellDamage.Effect] at effect
      split_ifs at effect with legal
      · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
        have zero := ActivatedResourceResolution.damage_stats _ _ _ _ h0
        have one := ActivatedResourceResolution.damage_stats _ _ _ _ h1
        unfold SharedTemporaryFrames.stats
        simpa [objects,SharedTemporaryFrames.stats,Array.set_val_eq,List.map_append] using congrArg₂ List.append zero one
      · subst after; rfl
  · cases target with
    | Player player =>
      obtain ⟨life,hl,rfl⟩ := effect
      cases player <;> simp [graveCredit,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
    | Creature id =>
      simp only [SpellDamage.Effect] at effect
      split_ifs at effect with legal
      · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
        simp [graveCredit,Array.set_val_eq,h0.2.2.2.1,h1.2.2.2.1]
      · subst after; exact le_rfl

/-- Every shared instruction either preserves temporary statistics, removes
objects, adds zero-stat tokens, or consumes its explicit modification charge. -/
theorem instruction (g after : Game) (spell : StackSpell) (instr : spells.Instruction)
    (first second failed : Bool) (safe : Safe instr)
    (effect : SharedInstruction.Effect g spell instr first second failed after)
    (fresh : InteractionIdentity.Fresh g) (positive : Nonnegative g) : Growth g after (charge instr) := by
  cases instr with
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
      cases choice : SpellInstruction.selected spell slot first second with
      | none =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]; exact unchanged g positive
      | some target =>
        exact damage g after target amount (by simpa only [choice] using effect.2) positive
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact SpellResourceInstruction.draw g after spell amount first second failed effect positive
  | Modify slot change =>
    simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      rw [same]
      exact weaken g g 0 _ (unchanged g positive) (Nat.zero_le _)
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]
        exact weaken g g 0 _ (unchanged g positive) (Nat.zero_le _)
      | Creature id =>
        exact SpellResourceInstruction.modify g after id change
          (by simpa only [choice] using effect.2) fresh positive safe
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      rw [same]; exact unchanged g positive
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]; exact unchanged g positive
      | Creature id =>
        exact SharedTemporaryPost.destroy g after id (by simpa only [choice] using effect.2) positive
  | AddCounters slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect] at effect
      cases choice : SpellInstruction.selected spell slot first second with
      | none =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]; exact unchanged g positive
      | some target =>
        cases target with
        | Player player =>
          have same : after = g := by simpa only [choice] using effect.2
          rw [same]; exact unchanged g positive
        | Creature id =>
          exact SharedTemporaryFrames.counters g after amount id (by simpa only [choice] using effect.2) positive
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact SharedTemporaryFrames.tokens g after spell definition amount first second failed effect positive

#print axioms instruction
end SharedTemporaryInstruction
