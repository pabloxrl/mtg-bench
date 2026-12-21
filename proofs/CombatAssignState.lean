import CombatBlocks

namespace CombatState
open TwoDeck DeploymentState

def assign (s : State) (i : Nat) (c : Combat) (xs : List Nat) : State :=
  {s with combat := s.combat.set i {c with assigned := xs}}

set_option maxHeartbeats 1000000 in
theorem assign_valid {decks s} (h : Valid decks s) (hp : s.phase = .damage)
    (i : Nat) (c : Combat) (hc : s.combat[i]? = some c) (xs : List Nat)
    (hlen : xs.length = c.blockers.length)
    (hpower : ∀ a ∈ (s.seats s.active).board, a.id = c.attacker → c.assignedPlayer + xs.sum ≤ combatPower a)
    (hpending : ∃ d ∈ (assign s i c xs).combat,
      ∃ a ∈ (s.seats s.active).board, a.id = d.attacker ∧
        d.blockers ≠ [] ∧ dealsDamage s a = true ∧ d.assignedPlayer + d.assigned.sum < combatPower a) :
    Valid decks (assign s i c xs) := by
  have hi : i < s.combat.length := List.getElem?_eq_some_iff.mp hc |>.1
  have hci : s.combat[i] = c := (List.getElem?_eq_some_iff.mp hc).2
  have hcm : c ∈ s.combat := List.mem_of_getElem? hc
  have he := entries h c hcm
  have hnew : Entry (assign s i c xs) {c with assigned := xs} := by
    obtain ⟨⟨a,ha,hid,hl,ht,hsk,_⟩,_,hblocked,hblocks,_,_⟩ := he
    exact ⟨⟨a,ha,hid,hl,ht,hsk,hpower a ha hid⟩,hlen,hblocked,hblocks,
      by simp [assign,hp],by simp [assign,hp]⟩
  have hentries : ∀ d ∈ (assign s i c xs).combat, Entry (assign s i c xs) d := by
    intro d hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact entries h d hd
    · exact hnew
  have hids : (assign s i c xs).combat.map Combat.attacker = s.combat.map Combat.attacker := by
    simp only [assign, List.map_set]
    have he : (s.combat.map Combat.attacker)[i]'(by simpa using hi) = c.attacker := by simp [hci]
    rw [← he]
    exact List.set_getElem_self _
  have hblocks : (assign s i c xs).combat.flatMap Combat.blockers = s.combat.flatMap Combat.blockers := by
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    simp only [assign, List.map_set]
    have he : (s.combat.map Combat.blockers)[i]'(by simpa using hi) = c.blockers := by simp [hci]
    rw [← he]
    exact List.set_getElem_self _
  have hpend : ∃ d ∈ (assign s i c xs).combat, d.blockers ≠ [] ∧
      ∃ a ∈ (s.seats s.active).board, a.id = d.attacker ∧ dealsDamage s a = true ∧ d.assignedPlayer + d.assigned.sum < combatPower a := by
    obtain ⟨d,hd,a,ha,hid,hb,hel,hs⟩ := hpending
    exact ⟨d,hd,hb,a,ha,hid,hel,hs⟩
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,empty,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,h14,priority,empty,stacked,?_,?_,?_,?_,hentries,?_,?_⟩
  all_goals simp_all [assign,hp,dealsDamage]

theorem assign_budget (s : State) (i : Nat) (c : Combat) (xs : List Nat) (h : Budget s) :
    Budget (assign s i c xs) := h

theorem assign_clock (s : State) (i : Nat) (c : Combat) (xs : List Nat) (h : LifeClock s) :
    LifeClock (assign s i c xs) := h

end CombatState
