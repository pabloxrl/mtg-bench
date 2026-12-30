import AdvancedAccumulate
import SpellCombatLookupBudget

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

def effectivePower (p : Permanent) : Nat :=
  ((TwoDeck.power p.card.val : Int) + p.temporary.power.val).toNat

def potential (g : Game) (player : Player) (id : U8) : Nat :=
  SpellCombatLookupBudget.potential (board g player).val effectivePower id

def powerSum (g : Game) (player : Player) (ids : List U8) : Nat :=
  (ids.map (potential g player)).sum

theorem blocker_defender (g : Game) (c : Combat) (a : Permanent) (j : Nat) :
    spent (index (Foundation.other g.active)) (blockerEvents g c a j) ≤
      potential g (Foundation.other g.active) c.blockers.val[j]! := by
  have hn := index_other g.active
  unfold blockerEvents potential SpellCombatLookupBudget.potential
  split
  · simp [spent]
  · rename_i blocker found
    simp only [found,Option.map_some,Option.getD_some]
    rw [spent_append]
    split_ifs <;> simp [spent,controller,amount,hn,effectivePower] <;> omega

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


theorem sum_take_succ {α : Type} (xs : List α) (value : α → Nat) (n : Nat) (hn : n < xs.length) :
    ((xs.take (n+1)).map value).sum = ((xs.take n).map value).sum + value xs[n] := by
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hn,Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem events_defender (g : Game) (c : Combat) (a : Permanent) (n : Nat)
    (hn : n ≤ c.blockers.val.length) :
    spent (index (Foundation.other g.active)) (events g c a n) ≤
      powerSum g (Foundation.other g.active) (c.blockers.val.take n) := by
  induction n with
  | zero => simp [events,spent,powerSum]
  | succ n ih =>
    have hb := blocker_defender g c a n
    have ih := ih (by omega)
    have index : n < c.blockers.val.length := by omega
    rw [getElem!_pos c.blockers.val n index] at hb
    rw [events_succ,spent_append]
    unfold powerSum at *
    rw [sum_take_succ _ _ _ index]
    omega

theorem combat_active (g : Game) (c : Combat)
    (he : c.assigned.length = c.blockers.length)
    (hs : c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ potential g g.active c.attacker) :
    spent (index g.active) (combatEvents g c) ≤ potential g g.active c.attacker := by
  unfold combatEvents
  split
  · simp [spent]
  · rename_i a ha
    have hp : potential g g.active c.attacker = effectivePower a := by
      simp [potential,SpellCombatLookupBudget.potential,ha]
    rw [hp] at hs ⊢
    have he' : c.assigned.val.length = c.blockers.length := he
    have hb := events_active g c a c.blockers.length (by omega)
    have hbe : c.assigned.val.take c.blockers.length = c.assigned.val := by
      rw [← he]; exact List.take_length
    rw [hbe] at hb
    rw [spent_append]
    by_cases hempty : c.blockers.val = []
    · have hzero : c.blockers.length = 0 := by change c.blockers.val.length = 0; simp [hempty]
      simp only [hzero,events,List.range_zero,List.flatMap_nil]
      unfold playerAmount
      simp only [hempty,List.isEmpty_nil,↓reduceIte]
      split_ifs <;> simp [spent,controller,amount,effectivePower] <;> omega
    · have hface : playerAmount g c a = c.assigned_player.val := by simp [playerAmount,hempty]
      split_ifs <;> simp only [spent_single,spent_nil,controller,amount,hface,↓reduceIte,Nat.zero_add] <;> omega

theorem combat_defender (g : Game) (c : Combat) :
    spent (index (Foundation.other g.active)) (combatEvents g c) ≤
      powerSum g (Foundation.other g.active) c.blockers.val := by
  have hn := index_other g.active
  unfold combatEvents
  split
  · simp [spent]
  · rename_i a ha
    have hb := events_defender g c a c.blockers.length (by rfl)
    have full : c.blockers.val.take c.blockers.length = c.blockers.val := List.take_length
    rw [full] at hb
    rw [spent_append]
    split_ifs <;> simpa [spent,controller,amount,hn] using hb

theorem all_active (g : Game) (n : Nat) (hn : n ≤ g.combat.val.length)
    (he : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ potential g g.active c.attacker) :
    spent (index g.active) (allEvents g n) ≤ powerSum g g.active ((g.combat.val.take n).map Combat.attacker) := by
  induction n with
  | zero => simp [allEvents,spent,powerSum]
  | succ n ih =>
    have hi := ih (by omega)
    have idx : n < g.combat.val.length := by omega
    have hm := List.getElem_mem idx
    have hc := combat_active g g.combat.val[n] (he _ hm).1 (he _ hm).2
    rw [allEvents_succ g n idx,spent_append]
    simp only [powerSum,List.map_map,Function.comp_def] at hi ⊢
    rw [sum_take_succ _ _ _ idx]
    omega

def blockersCount (g : Game) (n : Nat) : Nat :=
  ((g.combat.val.take n).map (fun c => c.blockers.length)).sum

def blockerIds (g : Game) (n : Nat) : List U8 :=
  (g.combat.val.take n).flatMap (fun c => c.blockers.val)

theorem all_defender (g : Game) (n : Nat) (hn : n ≤ g.combat.val.length) :
    spent (index (Foundation.other g.active)) (allEvents g n) ≤
      powerSum g (Foundation.other g.active) (blockerIds g n) := by
  induction n with
  | zero => simp [allEvents,spent,powerSum,blockerIds]
  | succ n ih =>
    have hi := ih (by omega)
    have idx : n < g.combat.val.length := by omega
    have hc := combat_defender g g.combat.val[n]
    have step : blockerIds g (n+1) = blockerIds g n ++ g.combat.val[n].blockers.val := by
      unfold blockerIds
      rw [List.take_add_one]
      simp only [List.getElem?_eq_getElem idx,Option.toList_some,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [allEvents_succ g n idx,spent_append,step]
    simp only [powerSum,List.map_append,List.sum_append] at hi hc ⊢
    omega

/-- Life gain is bounded by the aggregate power of distinct participating
    battlefield objects, allowing temporary changes without spending an object twice. -/
theorem gain_bound (g : Game)
    (attackers : (g.combat.val.map Combat.attacker).Nodup)
    (blockers : (blockerIds g g.combat.length).Nodup)
    (powers : ∀ player, ((board g player).val.map effectivePower).sum ≤ 200)
    (he : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ potential g g.active c.attacker)
    (p : Player) :
    (record ⟨List.replicate 240 0,List.replicate 240 false,List.replicate 2 0,0⟩
      (allEvents g g.combat.length)).gain[index p]! ≤ 200 := by
  have hi : index p < 2 := by cases p <;> decide
  have hr := record_gain_bound
    ⟨List.replicate 240 0,List.replicate 240 false,List.replicate 2 0,0⟩
    (allEvents g g.combat.length) (index p) (by simpa using hi)
  have hz : (List.replicate 2 0 : List Nat)[index p]! = 0 := by cases p <;> rfl
  simp only [hz,Nat.zero_add] at hr
  by_cases hp : p = g.active
  · subst p
    have hs := all_active g g.combat.length (by rfl) he
    have bound := SpellCombatLookupBudget.sum_bound (board g g.active).val _ effectivePower attackers
    have cap := powers g.active
    have full : g.combat.val.take g.combat.length = g.combat.val := List.take_length
    rw [full] at hs
    have capbound : powerSum g g.active (g.combat.val.map Combat.attacker) ≤ 200 := bound.trans cap
    omega
  · have hpo : p = Foundation.other g.active := by
      have opposite : ∀ a b : Player, a ≠ b → a = Foundation.other b := by
        intro a b different
        cases a <;> cases b
        · exact (different rfl).elim
        · rfl
        · rfl
        · exact (different rfl).elim
      exact opposite p g.active hp
    rw [hpo] at hr ⊢
    have hs := all_defender g g.combat.length (by rfl)
    have bound := SpellCombatLookupBudget.sum_bound (board g (Foundation.other g.active)).val _ effectivePower blockers
    have cap := powers (Foundation.other g.active)
    have capbound : powerSum g (Foundation.other g.active) (blockerIds g g.combat.length) ≤ 200 := bound.trans cap
    omega

#print axioms gain_bound
end AdvancedBudget
