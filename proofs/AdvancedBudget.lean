import AdvancedAccumulate

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedBudget
open AdvancedEvents AdvancedLedger AdvancedAccumulate AdvancedSurvivors

def controller : Event → Nat
  | .creature p _ _ _ _ => p
  | .player p _ _ => p

def spent (p : Nat) (es : List Event) : Nat :=
  (es.map (fun e => if controller e = p then amount e else 0)).sum

theorem gain_length (l : Ledger) (e : Event) : (applyEvent l e).gain.length = l.gain.length := by
  cases e <;> simp [applyEvent, creature, player]

theorem gain_set (xs : List Nat) (i p n : Nat) (hp : p < xs.length) :
    (xs.set i (xs[i]! + n))[p]! = xs[p]! + if i = p then n else 0 := by
  have hps : p < (xs.set i (xs[i]! + n)).length := by simpa using hp
  simp only [getElem!_pos xs p hp, getElem!_pos (xs.set i (xs[i]! + n)) p hps, List.getElem_set]
  split_ifs with he
  · subst i; simp [getElem!_pos, hp]
  · simp

theorem event_gain_bound (l : Ledger) (e : Event) (p : Nat) (hp : p < l.gain.length) :
    (applyEvent l e).gain[p]! ≤ l.gain[p]! + if controller e = p then amount e else 0 := by
  cases e with
  | creature owner target death life n =>
    simp only [applyEvent, creature, controller, amount]
    rw [gain_set _ owner p _ hp]
    by_cases he : owner = p <;> cases life <;> simp [he]
  | player owner life n =>
    simp only [applyEvent, player, controller, amount]
    rw [gain_set _ owner p _ hp]
    by_cases he : owner = p <;> cases life <;> simp [he]

theorem record_gain_length (l : Ledger) (es : List Event) : (record l es).gain.length = l.gain.length := by
  induction es generalizing l with
  | nil => rfl
  | cons e es ih => simpa [record, List.foldl_cons, gain_length] using ih (applyEvent l e)

theorem record_gain_bound (l : Ledger) (es : List Event) (p : Nat) (hp : p < l.gain.length) :
    (record l es).gain[p]! ≤ l.gain[p]! + spent p es := by
  induction es generalizing l with
  | nil => simp [record, spent]
  | cons e es ih =>
    have he := event_gain_bound l e p hp
    have hi := ih (applyEvent l e) (by simpa [gain_length] using hp)
    simp only [record, List.foldl_cons] at hi ⊢
    simp only [spent, List.map_cons, List.sum_cons]
    unfold spent at hi
    omega

@[simp] theorem spent_nil (p : Nat) : spent p [] = 0 := by simp [spent]

@[simp] theorem spent_single (p : Nat) (e : Event) : spent p [e] = (if controller e = p then amount e else 0) := by simp [spent]

theorem spent_append (p : Nat) (a b : List Event) : spent p (a ++ b) = spent p a + spent p b := by
  simp [spent]

theorem index_other (p : mtg_engine.Player) : index p ≠ index (Foundation.other p) := by cases p <;> decide

theorem blocker_active (g : Game) (c : Combat) (a : Permanent) (j : Nat) :
    spent (index g.active) (blockerEvents g c a j) ≤ (c.assigned.val[j]!).val := by
  have hn := index_other g.active
  unfold blockerEvents
  split
  · simp [spent]
  · rw [spent_append]
    split_ifs <;> simp [spent, controller, amount, Ne.symm hn]

theorem blocker_defender (g : Game) (h : Domain g) (c : Combat) (a : Permanent) (j : Nat) :
    spent (index (Foundation.other g.active)) (blockerEvents g c a j) ≤ 5 := by
  have hn := index_other g.active
  unfold blockerEvents
  split
  · simp [spent]
  · rename_i blocker hb
    have hm := List.mem_of_find?_eq_some hb
    have hp := power_bound blocker.card (h.cards _ blocker hm)
    rw [AdvancedPending.power_facts blocker.card (h.cards _ blocker hm)] at hp
    rw [spent_append]
    split_ifs <;> simp [spent, controller, amount, hn] <;> omega

theorem events_active (g : Game) (c : Combat) (a : Permanent) (n : Nat)
    (hn : n ≤ c.assigned.val.length) :
    spent (index g.active) (events g c a n) ≤ CombatAllocation.total (c.assigned.val.take n) := by
  induction n with
  | zero => simp [events, spent, CombatAllocation.total]
  | succ n ih =>
    have hb := blocker_active g c a n
    have hi := ih (by omega)
    have hidx : n < c.assigned.val.length := by omega
    have he : CombatAllocation.total (c.assigned.val.take (n+1)) =
        CombatAllocation.total (c.assigned.val.take n) + c.assigned.val[n].val := by
      rw [List.take_add_one]
      simp [hidx, CombatAllocation.total]
    rw [events_succ, spent_append, he]
    rw [getElem!_pos c.assigned.val n hidx] at hb
    omega

theorem events_defender (g : Game) (h : Domain g) (c : Combat) (a : Permanent) (n : Nat) :
    spent (index (Foundation.other g.active)) (events g c a n) ≤ 5*n := by
  induction n with
  | zero => simp [events, spent]
  | succ n ih =>
    have hb := blocker_defender g h c a n
    rw [events_succ, spent_append]
    omega

theorem combat_active (g : Game) (h : Domain g) (c : Combat)
    (he : c.assigned.length = c.blockers.length)
    (hs : c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 5) :
    spent (index g.active) (combatEvents g c) ≤ 5 := by
  unfold combatEvents
  split
  · simp [spent]
  · rename_i a ha
    have ham := List.mem_of_find?_eq_some ha
    have hcard := h.cards _ a ham
    have hp := power_bound a.card hcard
    rw [AdvancedPending.power_facts a.card hcard] at hp
    have he' : c.assigned.val.length = c.blockers.length := he
    have hb := events_active g c a c.blockers.length (by omega)
    have hbe : c.assigned.val.take c.blockers.length = c.assigned.val := by
      rw [← he]; exact List.take_length
    rw [hbe] at hb
    rw [spent_append]
    by_cases hempty : c.blockers.val = []
    · have hzero : c.blockers.length = 0 := by change c.blockers.val.length = 0; simp [hempty]
      simp only [hzero, events, List.range_zero, List.flatMap_nil]
      unfold playerAmount
      simp only [hempty, List.isEmpty_nil, ↓reduceIte]
      split_ifs <;> simp [spent, controller, amount] <;> omega
    · have hface : playerAmount g c a = c.assigned_player.val := by simp [playerAmount, hempty]
      split_ifs <;> simp only [spent_single, spent_nil, controller, amount, hface, ↓reduceIte, Nat.zero_add] <;> omega

theorem combat_defender (g : Game) (h : Domain g) (c : Combat) :
    spent (index (Foundation.other g.active)) (combatEvents g c) ≤ 5*c.blockers.length := by
  have hn := index_other g.active
  unfold combatEvents
  split
  · simp [spent]
  · rename_i a ha
    have hb := events_defender g h c a c.blockers.length
    rw [spent_append]
    split_ifs <;> simpa [spent, controller, amount, hn] using hb

theorem all_active (g : Game) (h : Domain g) (n : Nat) (hn : n ≤ g.combat.val.length)
    (he : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 5) :
    spent (index g.active) (allEvents g n) ≤ 5*n := by
  induction n with
  | zero => simp [allEvents, spent]
  | succ n ih =>
    have hi := ih (by omega)
    have hm := List.getElem_mem (by omega : n < g.combat.val.length)
    have hc := combat_active g h g.combat.val[n] (he _ hm).1 (he _ hm).2
    rw [allEvents_succ g n (by omega), spent_append]
    omega

def blockersCount (g : Game) (n : Nat) : Nat :=
  ((g.combat.val.take n).map (fun c => c.blockers.length)).sum

theorem all_defender (g : Game) (h : Domain g) (n : Nat) (hn : n ≤ g.combat.val.length) :
    spent (index (Foundation.other g.active)) (allEvents g n) ≤ 5*blockersCount g n := by
  induction n with
  | zero => simp [allEvents, spent, blockersCount]
  | succ n ih =>
    have hi := ih (by omega)
    have hc := combat_defender g h g.combat.val[n]
    have he : blockersCount g (n+1) = blockersCount g n + g.combat.val[n].blockers.length := by
      simp only [blockersCount, List.take_add_one, List.getElem?_eq_getElem (by omega : n < g.combat.val.length),
        Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [allEvents_succ g n (by omega), spent_append, he]
    omega

/-- Each controller can gain at most its forty creatures' five power per step.
    This bound, unlike the loop's coarse overflow bound, composes across turns. -/
theorem gain_bound (g : Game) (h : Domain g) (hc : g.combat.length ≤ 40)
    (hb : blockersCount g g.combat.length ≤ 40)
    (he : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 5)
    (p : mtg_engine.Player) :
    (record ⟨List.replicate 80 0, List.replicate 80 false, List.replicate 2 0, 0⟩
      (allEvents g g.combat.length)).gain[index p]! ≤ 200 := by
  have hi : index p < 2 := by cases p <;> decide
  have hr := record_gain_bound
    ⟨List.replicate 80 0, List.replicate 80 false, List.replicate 2 0, 0⟩
    (allEvents g g.combat.length) (index p) (by simpa using hi)
  have hz : (List.replicate 2 0 : List Nat)[index p]! = 0 := by cases p <;> rfl
  simp only [hz, Nat.zero_add] at hr
  by_cases hp : p = g.active
  · subst p
    have hs := all_active g h g.combat.length (by rfl) he
    omega
  · have hpo : p = Foundation.other g.active := by cases hga : g.active <;> cases p <;> simp_all [Foundation.other]
    rw [hpo] at hr
    rw [hpo]
    have hs := all_defender g h g.combat.length (by rfl)
    omega

end AdvancedBudget
