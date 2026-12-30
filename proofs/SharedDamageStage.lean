import SharedCleanupProgress
import SharedPriorityShape
import SharedAssignmentCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageStage
open SharedCombatAdvance SharedStageRank
noncomputable section

/-- A completed damage step opens its later response stage; a pending
allocation keeps the exact state. Terminal combat is explicit. -/
theorem transition (g r : Game) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (h : Transition g r) :
    r = g ∨ (r.turn = g.turn ∧ stage r < stage g) ∨ r.outcome ≠ none := by
  cases h with
  | pending i next => exact Or.inl rfl
  | terminal resolved next effect over => exact Or.inr (Or.inr over)
  | normal resolved pruned next effect live normal frame retained =>
    have fields := SharedCombatClock.effect_frames effect
    have original : g.first_damage_step = false := fields.2.2.1.symm.trans normal
    apply Or.inr ∘ Or.inl
    rw [frame]
    exact ⟨fields.1,by simp [stage,opened,point,phase,original]⟩
  | early resolved pruned next effect live first frame retained =>
    have fields := SharedCombatClock.effect_frames effect
    have original : g.first_damage_step = true := fields.2.2.1.symm.trans first
    apply Or.inr ∘ Or.inl
    rw [frame]
    exact ⟨fields.1,by simp [stage,opened,point,phase,original]⟩

def assigned (g : Game) : Nat :=
  (g.combat.val.map (fun c => c.assigned_player.val + CombatAllocation.total c.assigned.val)).sum

def Changed (g r : Game) : Prop :=
  (SharedPriorityShape.Same g r ∧ assigned r = assigned g + 1) ∨
    SharedCleanupProgress.Advances g r ∨ r.outcome ≠ none

theorem allocated (g r : Game) (i : Usize) (c : Combat) (xs : alloc.vec.Vec U16) (face : U16)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (increment : assigned (SharedAllocationFrame.allocated g i c xs face) = assigned g + 1)
    (h : Transition (SharedAllocationFrame.allocated g i c xs face) r) :
    Changed g (SharedActionNormalize.state r) := by
  rcases transition (SharedAllocationFrame.allocated g i c xs face) r phase point h with same | advanced | over
  · rw [same]
    exact Or.inl ⟨rfl,increment⟩
  · exact Or.inr (Or.inl (Or.inl advanced))
  · exact Or.inr (Or.inr over)

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (assignedBefore : SharedAllocations.Valid g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (bounded : face.val + CombatAllocation.total xs.val ≤ SharedCombatBudget.potential g g.active c.attacker)
    (increment : assigned (SharedAllocationFrame.allocated g i c xs face) = assigned g + 1) :
    Game.advance_damage (SharedAllocationFrame.allocated g i c xs face)
      ⦃ r => Changed g (SharedActionNormalize.state r) ⦄ := by
  let next := SharedAllocationFrame.allocated g i c xs face
  have core := SharedAllocationFrame.core decks g before i c xs face
  have membership := SharedAllocationFrame.membership g combat i c selected xs face length
  have assignments := SharedAllocationFrame.allocations g assignedBefore i c selected xs face length bounded
  have ready := SharedDamageReadiness.ready decks next core membership live positive point assignments
  apply WP.spec_mono (SharedCombatAdvance.advance decks next core.toDefined ready)
  exact fun r h => allocated g r i c xs face phase point increment h.1

#print axioms transition
#print axioms allocated
#print axioms advance
end
end SharedDamageStage
