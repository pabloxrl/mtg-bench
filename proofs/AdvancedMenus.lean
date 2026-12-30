import LegacyCharacteristics
import TriggerPlacement
import AdvancedResolve
import AdvancedTrample

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedMenus
open AdvancedSurvivors AdvancedPending AdvancedResolve

noncomputable def choices (g : Game) (c : Combat) : List Action :=
  (if AdvancedTrample.permitted g c then [.AssignPlayer c.attacker] else []) ++
    c.blockers.val.map (fun b => .Assign c.attacker b) ++ [.Concede]

def Menu (g : Game) (actions : List Action) : Prop :=
  (Next g none ∧ actions = [.Concede]) ∨
  ∃ (i : Usize) (c : Combat), Next g (some i) ∧ g.combat.val[i.val]? = some c ∧ actions = choices g c

@[step] theorem assignment_loop (c : Combat) (hb : c.blockers.length ≤ 40)
    (initial : alloc.vec.Vec Action) (hp : initial.length ≤ 1) :
    Game.decision_actions_loop6 initial c 0#usize
      ⦃ r => r.val = initial.val ++ c.blockers.val.map (fun b => .Assign c.attacker b) ⦄ := by
  unfold Game.decision_actions_loop6
  apply loop.spec_decr_nat
    (fun x => c.blockers.length - x.2.val)
    (fun x => x.2.val ≤ c.blockers.length ∧
      x.1.val = initial.val ++ (c.blockers.val.take x.2.val).map (fun b => .Assign c.attacker b))
  · rintro ⟨actions,i⟩ ⟨hi,ha⟩
    dsimp only at hi ha
    have hl : actions.length ≤ 1+i.val := by
      change actions.val.length ≤ 1+i.val
      rw [ha, List.length_append, List.length_map]
      have ht := List.length_take_le i.val c.blockers.val
      change initial.val.length ≤ 1 at hp
      omega
    unfold Game.decision_actions_loop6.body
    by_cases hlt : i < alloc.vec.Vec.len c.blockers
    · have hidx : i.val < c.blockers.val.length := by scalar_tac
      have ht := List.take_add_one (l := c.blockers.val) (i := i.val)
      simp only [hlt, ↓reduceIte]
      step
      step
      step
      all_goals simp_all only [ht, List.getElem?_eq_getElem hidx, Option.toList_some, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = c.blockers.length := by scalar_tac
      simpa [hend] using ha
  · simp

@[step] theorem menu (g : Game) (h : AdvancedAccumulate.Domain g)
    (htough : ∀ player, ∀ p ∈ (board g player).val,
      (Mana.facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767)
    (hcs : g.combat.length ≤ 40)
    (he : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40 ∧ c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 23)
    (hp : g.phase = .Damage) (ho : g.outcome = none) (point : g.priority_point = none) (emptyTriggers : g.triggers.pending.val = []) :
    Game.legal_actions g ⦃ r => Menu g r.val ⦄ := by
  unfold Game.legal_actions
  simp only [ho, point, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TriggerPlacement.empty_actor_eq _ emptyTriggers, bind_ok]
  unfold Game.decision_actions
  rw [index_exact]
  simp only [bind_ok]
  have hb := idx_bound g.actor
  step
  simp only [hp]
  step with AdvancedPending.checked g hcs (h.boards _) (h.unique _) (h.cards _)
    (by
      intro p hp
      have hb := AdvancedAccumulate.power_bound p.card (h.cards _ p hp)
      have ht := h.powerBudget _ p hp
      exact LegacyCharacteristics.power p (h.physical _ p hp) (h.counters _ p hp) (by omega) ⟨ht.1, by omega⟩)
    (fun c hc => ⟨by have hh := he c hc; omega, (he c hc).2.2⟩) as ⟨pending,hn⟩
  cases pending with
  | none =>
    simp only
    step
    exact Or.inl ⟨hn, by simp_all⟩
  | some i =>
    have hnext := hn
    obtain ⟨hi,c,hc,hpending,hfirst⟩ := hn
    have hcm : c ∈ g.combat.val := List.mem_of_getElem? hc
    simp only
    step as ⟨found,hfound⟩
    have hfoundeq : found = c := by
      rw [List.getElem?_eq_getElem hi] at hc
      exact hfound.trans (Option.some.inj hc)
    rw [hfoundeq]
    step with AdvancedTrample.can_assign_player g c (he c hcm).1 (he c hcm).2.1
      h.boards h.unique h.cards
      (by
        intro player p hp
        have bounds := htough player p hp
        exact LegacyCharacteristics.toughness p (h.physical player p hp)
          (h.counters player p hp) bounds.1 bounds.2) as ⟨permitted,hpermitted⟩
    rw [hpermitted]
    by_cases ht : AdvancedTrample.permitted g c = true
    · simp only [ht, ↓reduceIte]
      step as ⟨initial,hinitial⟩
      step with assignment_loop c (he c hcm).1 initial (by simp [hinitial]) as ⟨actions,ha⟩
      have hlen : actions.length ≤ 41 := by
        change actions.val.length ≤ 41
        rw [ha]; simp [hinitial]
        have := (he c hcm).1; scalar_tac
      step as ⟨result,hr⟩
      exact Or.inr ⟨i,c,hnext,hc,by simp [choices, ht, hr, ha, hinitial]⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, bind_ok]
      step with assignment_loop c (he c hcm).1 (alloc.vec.Vec.new Action) (by simp) as ⟨actions,ha⟩
      have hlen : actions.length ≤ 41 := by
        change actions.val.length ≤ 41
        simp [ha]
        have := (he c hcm).1; scalar_tac
      step as ⟨result,hr⟩
      exact Or.inr ⟨i,c,hnext,hc,by simp [choices, ht, hr, ha]⟩

end AdvancedMenus
