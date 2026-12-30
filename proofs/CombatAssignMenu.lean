import CombatSnapshot
import AdvancedMenus

open Aeneas Aeneas.Std mtg_engine

namespace CombatAssignMenu
open CombatPending CombatMenus

def Menu (g : Game) (actions : List Action) : Prop :=
  (Next g none ∧ actions = [.Concede]) ∨
  ∃ (i : Usize) (c : Combat), Next g (some i) ∧ g.combat.val[i.val]? = some c ∧
    actions = AdvancedMenus.choices g c

@[step] theorem menu (g : Game) (h : CombatSnapshot.Domain g)
    (hp : g.phase = .Damage) (ho : g.outcome = none) (point : g.priority_point = none) (emptyTriggers : g.triggers.pending.val = []) :
    Game.legal_actions g ⦃ r => Menu g r.val ⦄ := by
  have hb : AdvancedAccumulate.Domain g := h.basic
  apply WP.spec_mono (AdvancedMenus.menu g hb (by
    intro player p hp
    have bounds := h.effective_toughness player p hp
    have base := SpellRegistry.base_toughness p.card (h.cards player p hp)
    omega) h.combat_bound
    (fun c hc => ⟨(h.references c hc).2.1,(h.references c hc).1,(h.assignments c hc).2⟩) hp ho point emptyTriggers)
  intro actions hm
  rcases hm with ⟨hn,ha⟩ | ⟨i,c,hn,hc,ha⟩
  · exact Or.inl ⟨(next_equiv h.toDomain none).mpr hn,ha⟩
  · exact Or.inr ⟨i,c,(next_equiv h.toDomain (some i)).mpr hn,hc,ha⟩

@[step] theorem blocker_index (c : Combat) (id : U8) (hb : c.blockers.length ≤ 40)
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
      exact False.elim (hi c (List.mem_of_getElem? hc) hp)
  | some i =>
    cases j with
    | none =>
      obtain ⟨_,c,hc,hp,_⟩ := hi
      exact False.elim (hj c (List.mem_of_getElem? hc) hp)
    | some j =>
      obtain ⟨_,c,hc,hp,hfirst⟩ := hi
      obtain ⟨_,d,hd,hq,hsecond⟩ := hj
      have he : i.val = j.val := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hl | hl
        · exact hsecond i.val hl c hc hp
        · exact hfirst j.val hl d hd hq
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
    Action.Assign a b ∈ AdvancedMenus.choices g c ↔ c.attacker = a ∧ b ∈ c.blockers.val := by
  have hm : Action.Assign a b ∈ c.blockers.val.map (fun bid => Action.Assign c.attacker bid) ↔
      c.attacker = a ∧ b ∈ c.blockers.val := by
    rw [List.mem_map]
    constructor
    · rintro ⟨bid,hbid,he⟩
      have hi := Action.Assign.inj he
      exact ⟨hi.1,hi.2 ▸ hbid⟩
    · rintro ⟨ha,hb⟩
      exact ⟨b,hb,by rw [ha]⟩
  unfold AdvancedMenus.choices
  split <;> simp [hm]

theorem player_mem (g : Game) (c : Combat) (a : U8) :
    Action.AssignPlayer a ∈ AdvancedMenus.choices g c ↔
      c.attacker = a ∧ AdvancedTrample.permitted g c = true := by
  unfold AdvancedMenus.choices
  split
  · rename_i ht
    simp [ht]
    exact eq_comm
  · simp_all

end CombatAssignMenu
