import SharedDamageMenu
import SharedCombatLookup
import SharedCombatBudget

open Aeneas Aeneas.Std mtg_engine
namespace SharedAssignmentSelection
open AdvancedPending SharedDamageMenu

@[step] theorem blocker_index (c : Combat) (id : U8) (hb : c.blockers.length ≤ 240)
    (hm : id ∈ c.blockers.val) :
    Game.apply_loop5 id c 0#usize ⦃ r =>
      r.1 = c.attacker ∧ r.2.1 = c.blockers ∧ r.2.2.1 = c.blocked ∧ r.2.2.2.1 = c.assigned ∧
      r.2.2.2.2.1 = c.assigned_player ∧
      r.2.2.2.2.2.val < c.blockers.val.length ∧ c.blockers.val[r.2.2.2.2.2.val]? = some id ⦄ := by
  obtain ⟨n,hn,he⟩ := List.getElem_of_mem hm
  unfold Game.apply_loop5
  apply loop.spec_decr_nat (fun i => c.blockers.length - i.val) (fun i => i.val ≤ n)
  · intro i hi
    unfold Game.apply_loop5.body
    have hidx : i.val < c.blockers.val.length := by omega
    step as ⟨bid,hbid⟩
    by_cases hid : bid = id
    · simp only [hid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨trivial,trivial,trivial,trivial,trivial,hidx,?_⟩
      simp only [List.getElem?_eq_getElem hidx]
      rw [← hbid, hid]
    · have hbool : (bid != id) = true := by simpa using hid
      simp only [hbool, ↓reduceIte]
      have hne : i.val ≠ n := by
        intro hh
        apply hid
        simpa [hbid, hh] using he
      step
      constructor <;> scalar_tac
  · simp

theorem next_unique {g : Game} {i j : Option Usize}
    (hi : Next g i) (hj : Next g j) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      obtain ⟨_,c,hc,hp,_⟩ := hj
      have bad := hi c (List.mem_of_getElem? hc)
      simp [hp] at bad
  | some i =>
    cases j with
    | none =>
      obtain ⟨_,c,hc,hp,_⟩ := hi
      have bad := hj c (List.mem_of_getElem? hc)
      simp [hp] at bad
    | some j =>
      obtain ⟨_,c,hc,hp,hfirst⟩ := hi
      obtain ⟨_,d,hd,hq,hsecond⟩ := hj
      have he : i.val = j.val := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hl | hl
        · have bad := hsecond i.val hl c hc
          simp [hp] at bad
        · have bad := hfirst j.val hl d hd
          simp [hq] at bad
      exact congrArg some (by scalar_tac)

theorem unique {g : Game} {a b : List Action} (ha : Menu g a) (hb : Menu g b) : a = b := by
  rcases ha with ⟨hn,rfl⟩ | ⟨i,c,hi,hc,rfl⟩
  · rcases hb with ⟨_,rfl⟩ | ⟨j,d,hj,hd,rfl⟩
    · rfl
    · have he := next_unique hn hj; contradiction
  · rcases hb with ⟨hn,rfl⟩ | ⟨j,d,hj,hd,rfl⟩
    · have he := next_unique hi hn; contradiction
    · have he := Option.some.inj (next_unique hi hj)
      subst j
      have hcd := Option.some.inj (hc.symm.trans hd)
      subst d
      rfl

theorem assign_mem (g : Game) (c : Combat) (a b : U8) :
    Action.Assign a b ∈ SharedDamageMenu.choices g c ↔ c.attacker = a ∧ b ∈ c.blockers.val := by
  have hm : Action.Assign a b ∈ c.blockers.val.map (fun bid => Action.Assign c.attacker bid) ↔
      c.attacker = a ∧ b ∈ c.blockers.val := by
    rw [List.mem_map]
    constructor
    · rintro ⟨bid,hbid,he⟩
      have hi := Action.Assign.inj he
      exact ⟨hi.1,hi.2 ▸ hbid⟩
    · rintro ⟨ha,hb⟩
      exact ⟨b,hb,by rw [ha]⟩
  unfold SharedDamageMenu.choices
  split <;> simp [hm]


theorem pending_bound (g : Game) (c : Combat) (pending : AdvancedPending.pending g c = true) :
    c.assigned_player.val + CombatAllocation.total c.assigned.val < SharedCombatBudget.potential g g.active c.attacker := by
  unfold AdvancedPending.pending at pending
  unfold SharedCombatBudget.potential SpellCombatLookupBudget.potential
  cases found : (AdvancedSurvivors.board g g.active).val.find? (fun p => p.id == c.attacker) with
  | none => simp [found] at pending
  | some p =>
    simp [found] at pending ⊢
    unfold SharedCombatBudget.effectivePower
    omega

theorem player_mem (g : Game) (c : Combat) (a : U8) :
    Action.AssignPlayer a ∈ SharedDamageMenu.choices g c ↔
      c.attacker = a ∧ SharedTrample.permitted g c = true := by
  unfold SharedDamageMenu.choices
  split
  · rename_i ht
    simp [ht]
    exact eq_comm
  · simp_all

#print axioms blocker_index
#print axioms unique
#print axioms pending_bound
end SharedAssignmentSelection
