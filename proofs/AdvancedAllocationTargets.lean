import CombatAssign

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationTargets
open CombatAllocation

/-- A target describes one damage step. `none` is the defending player;
    `some id` is a blocker. A later step has its own surviving participants. -/
abbrev Target := U8 → Option U8 → Nat

def amounts (t : Target) (c : Combat) : List Nat :=
  c.blockers.val.map (fun b => t c.attacker (some b))

def face (t : Target) (c : Combat) : Nat := t c.attacker none

def Eligible (g : Game) (c : Combat) : Prop :=
  ∃ p ∈ CombatPending.board g, p.id = c.attacker ∧ AdvancedParticipation.eligible g p = true

def Needs (g : Game) (c : Combat) : Prop := c.blockers.val ≠ [] ∧ Eligible g c

def Complete (t : Target) (c : Combat) : Prop :=
  c.assigned.val.map UScalar.val = amounts t c ∧ c.assigned_player.val = face t c

def Full (g : Game) (t : Target) : Prop := ∀ c ∈ g.combat.val, Complete t c

/-- Player-directed targets require the independent trample predicate once all
    requested blocker amounts have been assigned. There is no blocker order. -/
def PlayerLegal (g : Game) (t : Target) (c : Combat) : Prop :=
  0 < face t c → ∀ d : Combat, d.attacker = c.attacker → d.blockers = c.blockers →
    d.assigned.val.map UScalar.val = amounts t c → AdvancedTrample.permitted g d = true

structure Fits (g : Game) (t : Target) : Prop where
  blockers : ∀ c ∈ g.combat.val,
    List.Forall₂ (· ≤ ·) (c.assigned.val.map UScalar.val) (amounts t c)
  player : ∀ c ∈ g.combat.val, c.assigned_player.val ≤ face t c
  power : ∀ c ∈ g.combat.val, Needs g c →
    face t c + (amounts t c).sum = CombatPending.attackPower g c.attacker
  inactive : ∀ c ∈ g.combat.val, ¬Needs g c → Complete t c
  trample : ∀ c ∈ g.combat.val, PlayerLegal g t c

def assigned (g : Game) : Nat :=
  (g.combat.val.map (fun c => c.assigned_player.val + total c.assigned.val)).sum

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

theorem full_when_none {g t} (h : CombatPending.Domain g) (ht : Fits g t)
    (hn : CombatPending.Next g none) : Full g t := by
  intro c hc
  by_cases he : Needs g c
  · obtain ⟨p,hp,hid,hel⟩ := he.2
    have hsum := CombatPending.none_full h hn c hc he.1 ⟨p,hp,hid,hel⟩
    have hb := sum_le (ht.blockers c hc)
    have hf := ht.player c hc
    have htSum := ht.power c hc he
    change c.assigned_player.val + (c.assigned.val.map UScalar.val).sum = _ at hsum
    refine ⟨equal_of_sum (ht.blockers c hc) (by omega),by omega⟩
  · exact ht.inactive c hc he

/-- Fill blocker deficits first. When none remain, the player's remaining
    amount is positive and the target's lethal condition makes that choice legal. -/
theorem pick {g t c} (ht : Fits g t) (hc : c ∈ g.combat.val)
    (hp : CombatPending.Pending g c) :
    (∃ k, ∃ hk : k < c.blockers.val.length,
      c.assigned.val[k]!.val < t c.attacker (some c.blockers.val[k])) ∨
    (AdvancedTrample.permitted g c = true ∧ c.assigned_player.val < face t c) := by
  have hb := sum_le (ht.blockers c hc)
  have hf := ht.player c hc
  have hs := ht.power c hc ⟨hp.1,hp.2.2⟩
  by_cases hlt : (c.assigned.val.map UScalar.val).sum < (amounts t c).sum
  · obtain ⟨k,hka,hkb,hdef⟩ := deficit (ht.blockers c hc) hlt
    have hak : k < c.assigned.val.length := by simpa using hka
    have hbk : k < c.blockers.val.length := by simpa [amounts] using hkb
    refine Or.inl ⟨k,hbk,?_⟩
    simpa [amounts,getElem!_pos c.assigned.val k hak] using hdef
  · have heq : c.assigned.val.map UScalar.val = amounts t c :=
      equal_of_sum (ht.blockers c hc) (by omega)
    have hpend := hp.2.1
    change c.assigned_player.val + (c.assigned.val.map UScalar.val).sum < _ at hpend
    have hface : c.assigned_player.val < face t c := by omega
    exact Or.inr ⟨ht.trample c hc (by omega) c rfl rfl heq,hface⟩

theorem Fits.update {g t} (h : Fits g t) (i : Usize) (c : Combat)
    (hc : c ∈ g.combat.val) (hne : Needs g c) (xs : alloc.vec.Vec U16) (player : U16)
    (hx : List.Forall₂ (· ≤ ·) (xs.val.map UScalar.val) (amounts t c))
    (hf : player.val ≤ face t c) : Fits (AdvancedAllocationDomain.allocate g i c xs player) t := by
  constructor
  · intro d hd
    simp only [AdvancedAllocationDomain.allocate,alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.blockers d hd
    · exact hx
  · intro d hd
    simp only [AdvancedAllocationDomain.allocate,alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.player d hd
    · exact hf
  · intro d hd hn
    simp only [AdvancedAllocationDomain.allocate,alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.power d hd hn
    · exact h.power c hc hne
  · intro d hd hn
    simp only [AdvancedAllocationDomain.allocate,alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.inactive d hd hn
    · exact False.elim (hn hne)
  · intro d hd
    simp only [AdvancedAllocationDomain.allocate,alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.trample d hd
    · exact h.trample c hc

theorem sum_map_bound {α : Type} (xs : List α) (f : α → Nat) (bound : Nat)
    (h : ∀ x ∈ xs, f x ≤ bound) : (xs.map f).sum ≤ bound*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem assigned_bound {g} (h : CombatPending.Domain g) : assigned g ≤ 920 := by
  have hb := sum_map_bound g.combat.val (fun c => c.assigned_player.val + total c.assigned.val) 23
    (fun c hc => (h.assignments c hc).2)
  have hl := h.combat_bound
  unfold assigned
  change g.combat.val.length ≤ 40 at hl
  omega

/-- The full invariant gives the tighter whole-board bound even when a single
    creature is pumped. Distinct attackers cannot spend one object's power twice. -/
theorem assigned_reachable {decks g} (h : CombatInvariant.Inv decks g) : assigned g ≤ 200 := by
  have domain := AdvancedGameDomain.resolution h
  have sum_le (xs : List Combat)
      (bound : ∀ c ∈ xs, c.assigned_player.val + total c.assigned.val ≤ AdvancedBudget.potential g g.active c.attacker) :
      (xs.map (fun c => c.assigned_player.val + total c.assigned.val)).sum ≤
        (xs.map (fun c => AdvancedBudget.potential g g.active c.attacker)).sum := by
    induction xs with
    | nil => simp
    | cons c cs ih =>
      have head := bound c (by simp)
      have tail := ih (fun q hq => bound q (by simp [hq]))
      simp only [List.map_cons,List.sum_cons]
      omega
  have first := sum_le g.combat.val (fun c hc => (domain.assignedPower c hc).2)
  have second := SpellCombatLookupBudget.sum_bound (AdvancedSurvivors.board g g.active).val
    (g.combat.val.map Combat.attacker) AdvancedBudget.effectivePower domain.attackers
  have third := domain.powers g.active
  simp only [List.map_map,Function.comp_def] at second
  exact first.trans (second.trans third)

end AdvancedAllocationTargets
