import CombatAssignInvariant

open Aeneas Aeneas.Std mtg_engine

namespace CombatAllocationPlan
open CombatAllocation CombatSnapshot

abbrev Target := U8 → U8 → Nat

def targetList (t : Target) (c : Combat) : List Nat := c.blockers.val.map (t c.attacker)

def Fits (g : Game) (t : Target) : Prop := ∀ c ∈ g.combat.val,
  List.Forall₂ (· ≤ ·) (c.assigned.val.map UScalar.val) (targetList t c) ∧
  (c.blockers.val ≠ [] → (targetList t c).sum = CombatPending.attackPower g c.attacker)

def Full (g : Game) (t : Target) : Prop := ∀ c ∈ g.combat.val,
  c.assigned.val.map UScalar.val = targetList t c

def assigned (g : Game) : Nat := (g.combat.val.map (fun c => total c.assigned.val)).sum

theorem sum_le {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys) : xs.sum ≤ ys.sum := by
  induction h with
  | nil => simp
  | cons hxy hrest ih => simp only [List.sum_cons]; omega

theorem equal_of_sum {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys)
    (he : xs.sum = ys.sum) : xs = ys := by
  induction h with
  | nil => rfl
  | @cons x y xs ys hxy hrest ih =>
    have hb := sum_le hrest
    simp only [List.sum_cons] at he
    have hxy' : x = y := by omega
    have hs : xs.sum = ys.sum := by omega
    simp [hxy',ih hs]

theorem deficit {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys)
    (he : xs.sum < ys.sum) : ∃ n, ∃ hx : n < xs.length, ∃ hy : n < ys.length, xs[n] < ys[n] := by
  induction h with
  | nil => simp at he
  | @cons x y xs ys hxy hrest ih =>
    by_cases hlt : x < y
    · exact ⟨0,by simp,by simp,hlt⟩
    · have htail : xs.sum < ys.sum := by simp only [List.sum_cons] at he; omega
      obtain ⟨n,hx,hy,hn⟩ := ih htail
      exact ⟨n+1,by simpa using hx,by simpa using hy,by simpa using hn⟩

theorem forall₂_set {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys)
    (n v : Nat) (hn : n < ys.length) (hv : v ≤ ys[n]) :
    List.Forall₂ (· ≤ ·) (xs.set n v) ys := by
  induction h generalizing n with
  | nil => simp at hn
  | cons hxy hrest ih =>
    cases n with
    | zero => exact List.Forall₂.cons hv hrest
    | succ n => exact List.Forall₂.cons hxy (ih n (by simpa using hn) (by simpa using hv))

theorem sum_map_bound {α : Type} (xs : List α) (f : α → Nat) (bound : Nat)
    (h : ∀ x ∈ xs, f x ≤ bound) : (xs.map f).sum ≤ bound*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem assigned_bound {g} (h : Domain g) : assigned g ≤ 200 := by
  have hb := sum_map_bound g.combat.val (fun c => total c.assigned.val) 5
    (fun c hc => (h.assignments c hc).2)
  have hl := h.combat_bound
  unfold assigned
  change g.combat.val.length ≤ 40 at hl
  omega

theorem full_when_none {g t} (h : Domain g) (ht : Fits g t) (hn : CombatPending.Next g none) : Full g t := by
  intro c hc
  have hf := ht c hc
  apply equal_of_sum hf.1
  by_cases hb : c.blockers.val = []
  · have hlen := (h.references c hc).1
    have he : c.assigned.val = [] := by apply List.length_eq_zero_iff.mp; change c.assigned.val.length = c.blockers.val.length at hlen; simp_all
    simp [targetList,hb,he]
  · have he := CombatPending.none_full h.toDomain hn c hc hb
    simpa [total,hf.2 hb] using he

end CombatAllocationPlan
