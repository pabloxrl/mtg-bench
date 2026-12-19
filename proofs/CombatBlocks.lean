import CombatState

namespace CombatState
open TwoDeck DeploymentState

def addBlock (c : Combat) (b : Nat) : Combat :=
  {c with blockers := c.blockers ++ [b], assigned := c.assigned ++ [0], blocked := true}

def block (s : State) (i : Nat) (c : Combat) (b : Nat) : State :=
  {s with combat := s.combat.set i (addBlock c b)}

theorem flatMap_set_append_perm {α β} (xs : List α) (f : α → List β)
    (i : Nat) (a : α) (b : β) (hi : i < xs.length)
    (hf : f a = f xs[i] ++ [b]) :
    ((xs.set i a).flatMap f).Perm (xs.flatMap f ++ [b]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.flatMap_cons, List.getElem_cons_zero] at *
      rw [hf]
      simpa only [List.append_assoc] using
        (List.perm_append_comm : ([b] ++ xs.flatMap f).Perm (xs.flatMap f ++ [b])).append_left (f x)
    | succ i =>
      have hn : i < xs.length := by simpa using hi
      have hh := ih i hn (by simpa using hf)
      simpa only [List.set_cons_succ, List.flatMap_cons, List.append_assoc] using hh.append_left (f x)

set_option maxHeartbeats 2000000 in
theorem block_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .block) (ho : s.outcome = none)
    (i : Nat) (c : Combat) (hc : s.combat[i]? = some c)
    (b : Permanent) (hb : b ∈ (s.seats (other s.active)).board)
    (hland : ¬land b.card) (ht : b.tapped = false)
    (hfresh : b.id ∉ s.combat.flatMap Combat.blockers) :
    Valid decks (block s i c b.id) := by
  obtain ⟨hi, hci⟩ := List.getElem?_eq_some_iff.mp hc
  have hcm : c ∈ s.combat := hci ▸ List.getElem_mem hi
  have hentry := entries h c hcm
  have hadded : Entry s (addBlock c b.id) := by
    obtain ⟨⟨a, ha, hid, hal, hat, has, hsum⟩, hlen, hblocked, hblocks, hattack, hblock⟩ := hentry
    refine ⟨⟨a, ha, hid, hal, hat, has, by simpa [addBlock] using hsum⟩,
      by simpa [addBlock] using hlen, by simp [addBlock], ?_, by simp [hp], ?_⟩
    · intro id hm
      simp only [addBlock, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hblocks id hm
      · exact ⟨b, hb, rfl, hland, ht⟩
    · simpa [addBlock] using hblock
  have hflat : ((block s i c b.id).combat.flatMap Combat.blockers).Perm
      (s.combat.flatMap Combat.blockers ++ [b.id]) := by
    apply flatMap_set_append_perm s.combat Combat.blockers i (addBlock c b.id) b.id hi
    simp [addBlock, hci]
  have hids : (block s i c b.id).combat.map Combat.attacker = s.combat.map Combat.attacker := by
    simp only [block, List.map_set, addBlock]
    have he : (s.combat.map Combat.attacker)[i]'(by simpa using hi) = c.attacker := by simp [hci]
    rw [← he]
    exact List.set_getElem_self _
  have hn : (s.combat.flatMap Combat.blockers).Nodup := by
    rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_⟩; exact hn
  have hnewnd : ((block s i c b.id).combat.flatMap Combat.blockers).Nodup := by
    apply hflat.nodup_iff.mpr
    apply List.nodup_append.mpr
    refine ⟨hn, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    apply hfresh
    simpa only [hxy.trans hy] using hx
  have hentries : ∀ d ∈ (block s i c b.id).combat, Entry (block s i c b.id) d := by
    intro d hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact entries h d hd
    · exact hadded
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,empty,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,h14,priority,empty,stacked,?_,?_,?_,hnewnd,hentries,?_,?_⟩
  all_goals simp_all [block, hp, ho]

theorem block_budget (s : State) (i : Nat) (c : Combat) (b : Nat) (h : Budget s) :
    Budget (block s i c b) := h

end CombatState
