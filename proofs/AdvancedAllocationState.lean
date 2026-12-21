import CombatBlocks

namespace AdvancedAllocationState
open TwoDeck CombatState

def allocate (s : State) (i : Nat) (c : Combat) (xs : List Nat) (face : Nat) : State :=
  {s with combat := s.combat.set i {c with assigned := xs,assignedPlayer := face}}

theorem entries {decks s} (h : Valid decks s) (hp : s.phase = .damage)
    (i : Nat) (c : Combat) (hc : s.combat[i]? = some c) (xs : List Nat) (face : Nat)
    (hlen : xs.length = c.blockers.length)
    (hpower : ∀ a ∈ (s.seats s.active).board, a.id = c.attacker → face + xs.sum ≤ combatPower a) :
    ∀ d ∈ (allocate s i c xs face).combat, Entry (allocate s i c xs face) d := by
  have hcm := List.mem_of_getElem? hc
  have he := CombatState.entries h c hcm
  have hnew : Entry (allocate s i c xs face) {c with assigned := xs,assignedPlayer := face} := by
    obtain ⟨⟨a,ha,hid,hl,ht,hsk,_⟩,_,hblocked,hblocks,_,_⟩ := he
    exact ⟨⟨a,ha,hid,hl,ht,hsk,hpower a ha hid⟩,hlen,hblocked,hblocks,
      by simp [allocate,hp],by simp [allocate,hp]⟩
  intro d hd
  rcases List.mem_or_eq_of_mem_set hd with hd | rfl
  · exact CombatState.entries h d hd
  · exact hnew

theorem attackers (s : State) (i : Nat) (c : Combat) (hc : s.combat[i]? = some c)
    (xs : List Nat) (face : Nat) :
    (allocate s i c xs face).combat.map Combat.attacker = s.combat.map Combat.attacker := by
  have hi := (List.getElem?_eq_some_iff.mp hc).1
  have hci := (List.getElem?_eq_some_iff.mp hc).2
  simp only [allocate,List.map_set]
  have he : (s.combat.map Combat.attacker)[i]'(by simpa using hi) = c.attacker := by simp [hci]
  rw [← he]
  exact List.set_getElem_self _

theorem blockers (s : State) (i : Nat) (c : Combat) (hc : s.combat[i]? = some c)
    (xs : List Nat) (face : Nat) :
    (allocate s i c xs face).combat.flatMap Combat.blockers = s.combat.flatMap Combat.blockers := by
  have hi := (List.getElem?_eq_some_iff.mp hc).1
  have hci := (List.getElem?_eq_some_iff.mp hc).2
  rw [List.flatMap_def,List.flatMap_def]
  congr 1
  simp only [allocate,List.map_set]
  have he : (s.combat.map Combat.blockers)[i]'(by simpa using hi) = c.blockers := by simp [hci]
  rw [← he]
  exact List.set_getElem_self _

end AdvancedAllocationState
