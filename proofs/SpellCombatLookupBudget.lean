import AdvancedEvents
import Mathlib.Data.List.Perm.Subperm

open Aeneas Aeneas.Std mtg_engine
namespace SpellCombatLookupBudget

/-- Missing objects contribute nothing. A live object's contribution is its
    current effective characteristic, not an immutable printed-card bound. -/
def potential (board : List Permanent) (value : Permanent → Nat) (id : U8) : Nat :=
  ((board.find? (fun p => p.id == id)).map value).getD 0

def selected (board : List Permanent) (ids : List U8) : List Permanent :=
  ids.filterMap (fun id => board.find? (fun p => p.id == id))

theorem selected_unique (board : List Permanent) (ids : List U8) (unique : ids.Nodup) :
    (selected board ids).Nodup := by
  apply List.Nodup.filterMap _ unique
  intro a b p ha hb
  have one := List.find?_some ha
  have two := List.find?_some hb
  simp only [beq_iff_eq] at one two
  exact one.symm.trans two

theorem selected_subset (board : List Permanent) (ids : List U8) : selected board ids ⊆ board := by
  intro p hp
  obtain ⟨id,hi,hp⟩ := List.mem_filterMap.mp hp
  exact List.mem_of_find?_eq_some hp

theorem sum_selected (board : List Permanent) (ids : List U8) (value : Permanent → Nat) :
    (ids.map (potential board value)).sum = ((selected board ids).map value).sum := by
  induction ids with
  | nil => simp [selected]
  | cons id ids ih =>
    cases hf : board.find? (fun p => p.id == id) <;> simp [potential,selected,hf] at ih ⊢ <;> exact ih

/-- Distinct announced object IDs cannot spend any battlefield object's
    power twice. The bound also covers disappeared targets. -/
theorem sum_bound (board : List Permanent) (ids : List U8) (value : Permanent → Nat)
    (unique : ids.Nodup) : (ids.map (potential board value)).sum ≤ (board.map value).sum := by
  have sub := (selected_unique board ids unique).subperm (selected_subset board ids)
  obtain ⟨permuted,perm,sublist⟩ := List.subperm_iff.mp sub
  have bound := (sublist.map value).sum_le_sum (fun _ _ => Nat.zero_le _)
  rw [(perm.map value).sum_eq] at bound
  rw [sum_selected]
  exact bound

#print axioms sum_bound
end SpellCombatLookupBudget
