import SharedFragmentReadiness

open Aeneas Aeneas.Std mtg_engine
namespace SharedFragmentProgram
open SharedInventoryFragment (Held)
noncomputable section

/-- Damage headroom is tracked separately from physical inventory and effect
credits. Both instructions receive the same targets selected before resolution. -/
def DamageReady (g : Game) (instruction : spells.Instruction) : Prop :=
  ∀ source slot amount, instruction = .Damage source slot (.Fixed amount) →
    ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.damage.val + amount.val ≤ 65535

theorem head {decks g held} (spell : StackSpell) (p : spells.Program)
    (core : SharedFragmentCore.Core decks g held (TokenCapacity.program p)
      (CounterCapacity.program p) (SharedTemporaryProgram.charge p))
    (safe : SharedTemporaryProgram.Safe p) (damage : DamageReady g p.first) :
    SharedInstruction.Ready g spell p.first := by
  apply SharedFragmentReadiness.instruction core spell p.first safe.1 _ _ damage
  · unfold TokenCapacity.program; omega
  · unfold CounterCapacity.program; omega

theorem next {decks g held} (spell : StackSpell) (p : spells.Program)
    (core : SharedFragmentCore.Core decks g held (TokenCapacity.program p)
      (CounterCapacity.program p) (SharedTemporaryProgram.charge p))
    (safe : SharedTemporaryProgram.Safe p) (origin : spell.card.val < 60)
    (middle : Game) (failedHead : Bool)
    (effect : SharedInstruction.Effect g spell p.first
      (SpellTargets.slotLegal g p spell.targets .First)
      (SpellTargets.slotLegal g p spell.targets .Second) failedHead middle)
    (instruction : spells.Instruction) (tail : p.second = some instruction)
    (damage : DamageReady middle instruction) : SharedInstruction.Ready middle spell instruction := by
  have one := SharedFragmentCore.instruction decks g middle held _ _ _ spell p.first _ _ failedHead core effect origin safe.1
    (show TokenCapacity.instruction p.first ≤ TokenCapacity.program p by unfold TokenCapacity.program; omega)
    (show CounterCapacity.instruction p.first ≤ CounterCapacity.program p by unfold CounterCapacity.program; omega)
    (show SpellResourceInstruction.charge p.first ≤ SharedTemporaryProgram.charge p by unfold SharedTemporaryProgram.charge; omega)
  apply SharedFragmentReadiness.instruction one spell instruction (safe.2 instruction tail) _ _ damage
  · simp [TokenCapacity.program,tail]
  · simp [CounterCapacity.program,tail]

theorem executed {decks g held} (spell : StackSpell) (p : spells.Program)
    (core : SharedFragmentCore.Core decks g held (TokenCapacity.program p)
      (CounterCapacity.program p) (SharedTemporaryProgram.charge p))
    (safe : SharedTemporaryProgram.Safe p) (origin : spell.card.val < 60)
    (after : Game) (first second failed : Bool)
    (effect : SharedProgram.Executed g after spell p first second failed) :
    SharedFragmentCore.Core decks after held 0 0 0 := by
  simpa only [Nat.sub_self] using SharedFragmentCore.program decks g after held _ _ _ spell p first second failed core
    effect origin safe (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem ordinary {decks g} (spell : StackSpell) (p : spells.Program)
    (core : SharedFragmentCore.Core decks g (SharedInventoryFragment.ordinary spell)
      (TokenCapacity.program p) (CounterCapacity.program p) (SharedTemporaryProgram.charge p))
    (safe : SharedTemporaryProgram.Safe p) (origin : spell.card.val < 60)
    (damageHead : DamageReady g p.first)
    (damageNext : ∀ middle failedHead, SharedInstruction.Effect g spell p.first
      (SpellTargets.slotLegal g p spell.targets .First) (SpellTargets.slotLegal g p spell.targets .Second) failedHead middle →
      ∀ instruction, p.second = some instruction → DamageReady middle instruction)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    SharedOrdinaryPost.Composition g spell p := by
  refine ⟨SharedFragmentReadiness.targets core,head spell p core safe damageHead,?_,?_⟩
  · intro middle failedHead effect instruction tail
    exact next spell p core safe origin middle failedHead effect instruction tail (damageNext middle failedHead effect instruction tail)
  · intro after failed effect
    have afterCore := executed spell p core safe origin after _ _ failed effect
    have frame := (SharedConservation.executed g after spell p _ _ failed effect).1
    apply SharedFragmentReadiness.ordinary_post spell afterCore
    · rw [frame]; exact combat
    · rw [frame]; exact blockers

theorem ability {decks g} (held : Held) (spell : StackSpell) (p : spells.Program)
    (core : SharedFragmentCore.Core decks g held (TokenCapacity.program p)
      (CounterCapacity.program p) (SharedTemporaryProgram.charge p))
    (safe : SharedTemporaryProgram.Safe p) (origin : spell.card.val < 60)
    (damageHead : DamageReady g p.first)
    (damageNext : ∀ middle failedHead, SharedInstruction.Effect g spell p.first
      (SpellTargets.slotLegal g p spell.targets .First) (SpellTargets.slotLegal g p spell.targets .Second) failedHead middle →
      ∀ instruction, p.second = some instruction → DamageReady middle instruction)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    SharedAbilityPost.Composition g spell p := by
  refine ⟨SharedFragmentReadiness.targets core,head spell p core safe damageHead,?_,?_⟩
  · intro middle failedHead effect instruction tail
    exact next spell p core safe origin middle failedHead effect instruction tail (damageNext middle failedHead effect instruction tail)
  · intro after failed effect
    have afterCore := executed spell p core safe origin after _ _ failed effect
    have frame := (SharedConservation.executed g after spell p _ _ failed effect).1
    apply SharedFragmentReadiness.cleanup afterCore
    · rw [frame]; exact combat
    · rw [frame]; exact blockers

#print axioms ordinary
#print axioms ability
end
end SharedFragmentProgram
