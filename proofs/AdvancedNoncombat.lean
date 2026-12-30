import AdvancedPreservation

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedNoncombat
open AdvancedEvents AdvancedLedger AdvancedAccumulate AdvancedSurvivors AdvancedResolve

def avoids (id : Nat) : Event → Prop
  | .creature _ target _ _ _ => target ≠ id
  | .player _ _ _ => True

def Outside (g : Game) (id : U8) : Prop :=
  ∀ c ∈ g.combat.val, c.attacker ≠ id ∧ id ∉ c.blockers.val

theorem event_length (l : Ledger) (e : Event) : (applyEvent l e).damage.length = l.damage.length := by
  cases e <;> simp [applyEvent, creature, player]

theorem event_unchanged (l : Ledger) (e : Event) (id : Nat) (hi : id < l.damage.length)
    (he : avoids id e) : (applyEvent l e).damage[id]! = l.damage[id]! := by
  cases e with
  | creature owner target death life n =>
    change target ≠ id at he
    simp only [applyEvent, creature]
    have hb : id < (l.damage.set target (l.damage[target]! + n)).length := by simpa using hi
    simp only [getElem!_pos l.damage id hi,
      getElem!_pos (l.damage.set target (l.damage[target]! + n)) id hb, List.getElem_set, he, ↓reduceIte]
  | player owner life n => rfl

theorem record_unchanged (l : Ledger) (es : List Event) (id : Nat)
    (hi : id < l.damage.length) (he : ∀ e ∈ es, avoids id e) :
    (record l es).damage[id]! = l.damage[id]! := by
  induction es generalizing l with
  | nil => rfl
  | cons e es ih =>
    have hhead := event_unchanged l e id hi (he e (by simp))
    have htail := ih (applyEvent l e) (by simpa [event_length] using hi) (fun d hd => he d (by simp [hd]))
    simpa [record, List.foldl_cons, hhead] using htail

theorem blocker_avoids (g : Game) (c : Combat) (a : Permanent) (j : Nat) (id : U8)
    (ha : a.id ≠ id) (hb : id ∉ c.blockers.val) (hj : j < c.blockers.val.length) :
    ∀ e ∈ blockerEvents g c a j, avoids id.val e := by
  unfold blockerEvents
  split
  · simp
  · rename_i blocker hfind
    have hbmatch := List.find?_some hfind
    have hbid : blocker.id = c.blockers.val[j] := by
      simpa [getElem!_pos, hj] using hbmatch
    have hbne : blocker.id ≠ id := by
      intro he
      have hm := List.getElem_mem hj
      apply hb
      rw [← hbid, he] at hm
      exact hm
    have han : a.id.val ≠ id.val := by intro he; apply ha; scalar_tac
    have hbn : blocker.id.val ≠ id.val := by intro he; apply hbne; scalar_tac
    split_ifs <;> simp_all [avoids]

theorem combat_avoids (g : Game) (c : Combat) (id : U8)
    (ha : c.attacker ≠ id) (hb : id ∉ c.blockers.val) :
    ∀ e ∈ combatEvents g c, avoids id.val e := by
  unfold combatEvents
  split
  · simp
  · rename_i a hfind
    have hamatch : a.id = c.attacker := by simpa using List.find?_some hfind
    have han : a.id ≠ id := by simpa [hamatch] using ha
    intro e he
    have hsplit := List.mem_append.mp he
    rcases hsplit with he | he
    · split_ifs at he <;> simp_all [avoids]
    · simp only [events, List.mem_flatMap, List.mem_range] at he
      obtain ⟨j,hj,hje⟩ := he
      exact blocker_avoids g c a j id han hb hj e hje

theorem all_avoids (g : Game) (id : U8) (h : Outside g id) :
    ∀ e ∈ allEvents g g.combat.length, avoids id.val e := by
  intro e he
  simp only [allEvents, List.take_length, List.mem_flatMap] at he
  obtain ⟨c,hc,hce⟩ := he
  exact combat_avoids g c id (h c hc).1 (h c hc).2 e hce

theorem zero_damage (g : Game) (id : U8) (hi : id.val < 80) (h : Outside g id) :
    (record ⟨List.replicate 240 0, List.replicate 240 false, List.replicate 2 0, 0⟩
      (allEvents g g.combat.length)).damage[id.val]! = 0 := by
  rw [record_unchanged _ _ id.val (by simp only [List.length_replicate]; omega) (all_avoids g id h)]
  simp only [getElem!_pos (List.replicate 240 0) id.val (by simp only [List.length_replicate]; omega), List.getElem_replicate]

end AdvancedNoncombat
