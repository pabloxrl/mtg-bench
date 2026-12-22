import TurnState

namespace DeploymentResolveState
open TwoDeck DeploymentState

def seat (s : Seat) (id card : Nat) : Seat :=
  {s with board := s.board ++ [{id,card,tapped := false,sick := true,damage := 0,temporaryPower := 0,temporaryToughness := 0,temporaryGrants := ⟨false,false,false,false,false,false,false,false,false⟩}]}

theorem seat_valid {deck s rest card} (h : seatValid deck s (rest ++ [card]))
    (id : Nat) (supported : card < 52) (permanent : land card ∨ 0 < toughness card) : seatValid deck (seat s id card) rest := by
  have total := seat_total_with_stack h
  have perm : (allCards (seat s id card) ++ rest).Perm (allCards s ++ (rest ++ [card])) := by
    simp only [allCards,seat,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.append_left
    apply List.Perm.append_left
    apply List.Perm.append_left
    exact List.perm_append_comm
  refine ⟨perm.trans h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_,?_⟩
  · simp only [seat,List.length_append,List.length_singleton] at total ⊢
    omega
  · intro p member
    simp only [seat,List.mem_append,List.mem_singleton] at member
    rcases member with member | rfl
    · exact h.2.2.2.2.2.2 p member
    · refine ⟨by change card < 52; omega,by simp,?_⟩
      rcases permanent with land | tough
      · exact Or.inl land
      · right
        change (0 : Int) < (toughness card : Int) + 0
        exact_mod_cast tough

def resolve (s : State) (rest : List (Nat × Player)) (controller : Player) (card : Nat) : State :=
  {s with
    seats := fun p => if p = controller then seat (s.seats p) s.nextId card else s.seats p,
    nextId := s.nextId + 1, stack := rest, stackTargets := s.stackTargets.dropLast, stackAbilities := s.stackAbilities.dropLast,
    actor := s.active, priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

theorem capacity {decks s} (h : Valid decks s) (budget : Budget s)
    {rest controller card} (stack : s.stack = rest ++ [(card,controller)]) : s.nextId < 80 := by
  have one := seat_total_with_stack (h.1 .one)
  have two := seat_total_with_stack (h.1 .two)
  have partition := stack_partition s.stack
  have nonempty : 0 < s.stack.length := by simp [stack]
  simp only [List.length_map] at one two
  unfold Budget used at budget
  omega

theorem ids (s : State) (rest : List (Nat × Player)) (controller : Player) (card : Nat) :
    (boardIds (resolve s rest controller card)).Perm (boardIds s ++ [s.nextId]) := by
  cases controller
  · simp [boardIds,resolve,seat,List.append_assoc]
    apply List.Perm.append_left
    simpa using (List.perm_append_comm : ([s.nextId] ++ (s.seats .two).board.map (·.id)).Perm ((s.seats .two).board.map (·.id) ++ [s.nextId]))
  · simp [boardIds,resolve,seat,List.append_assoc]

theorem valid {decks s} (h : Valid decks s) (budget : Budget s)
    (phase : s.phase ≠ .mulligan ∧ s.phase ≠ .bottom ∧ s.phase ≠ .cleanup)
    (priority : s.priorityPoint.isSome = true ∨ s.phase = .main1 ∨ s.phase = .main2)
    (live : s.outcome = none) (rest : List (Nat × Player)) (controller : Player) (card : Nat)
    (stack : s.stack = rest ++ [(card,controller)]) (supported : card < 52) (permanent : land card ∨ 0 < toughness card) :
    Valid decks (resolve s rest controller card) := by
  have cap := capacity h budget stack
  have seats : ∀ p, seatValid (decks p) ((resolve s rest controller card).seats p)
      ((rest.filter (fun spell => spell.2 == p)).map Prod.fst) := by
    intro p
    by_cases same : p = controller
    · subst p
      simp only [resolve,if_pos rfl]
      apply seat_valid (id := s.nextId) ?_ supported permanent
      simpa [stack] using h.1 controller
    · simpa [resolve,same,stack,beq_iff_eq,Ne.symm same] using h.1 p
  have identity := ids s rest controller card
  have fresh : s.nextId ∉ boardIds s := by
    intro member
    have bound := h.2.2.1 s.nextId member
    omega
  have nodup : (boardIds (resolve s rest controller card)).Nodup := by
    apply identity.nodup_iff.mpr
    simpa using List.nodup_append.mpr ⟨h.2.1,by simp,by
      intro a ha b hb eq
      simp only [List.mem_singleton] at hb
      exact fresh ((eq.trans hb) ▸ ha)⟩
  have below : ∀ id ∈ boardIds (resolve s rest controller card), id < (resolve s rest controller card).nextId := by
    intro id member
    have old := identity.mem_iff.mp member
    simp only [List.mem_append,List.mem_singleton] at old
    rcases old with old | rfl
    · have bound := h.2.2.1 id old
      change id < s.nextId + 1
      omega
    · exact Nat.lt_succ_self _
  have keep : ∀ player p, p ∈ (s.seats player).board → p ∈ ((resolve s rest controller card).seats player).board := by
    intro player p member
    by_cases same : player = controller
    · subst player
      simp [resolve,seat,member]
    · simpa [resolve,same] using member
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  refine ⟨seats,nodup,below,by change s.nextId + 1 ≤ 80; omega,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,?_,?_,h19,h20,h21,?_,?_,?_⟩
  · simp [resolve,phase.1,phase.2.1]
  · simp [resolve,phase.1]
  · simp [resolve,phase.2.1]
  · intro hm hb
    exact ⟨(h14 hm hb).1,by simp [resolve,priority]⟩
  · intro closed
    change s.phase ≠ .main1 ∧ s.phase ≠ .main2 ∧ s.priorityPoint = none at closed
    rcases priority with priority | priority | priority
    · simp [closed.2.2] at priority
    · exact False.elim (closed.1 priority)
    · exact False.elim (closed.2.1 priority)
  · intro spell member
    apply h17 spell
    rw [stack]
    exact List.mem_append_left _ member
  · simp [resolve,phase.2.2]
  · intro c member
    obtain ⟨⟨a,ha,id,land,tapped,sick,power⟩,length,blocked,defenders,attack,block⟩ := h22 c member
    refine ⟨⟨a,keep _ a ha,id,land,tapped,sick,power⟩,length,blocked,?_,attack,block⟩
    intro b hb
    obtain ⟨p,hp,id,land,tapped⟩ := defenders b hb
    exact ⟨p,keep _ p hp,id,land,tapped⟩
  · intro damage point
    change s.phase = .damage at damage
    change s.priorityPoint = none at point
    rcases priority with priority | priority | priority
    · simp [point] at priority
    · simp [damage] at priority
    · simp [damage] at priority
  · simp only [resolve,live]
    intro p
    have life : 0 < (s.seats p).life := by rw [live] at h24; exact h24 p
    split_ifs <;> exact life

theorem budget {s} (h : Budget s) (rest : List (Nat × Player)) (controller : Player) (card : Nat) :
    Budget (resolve s rest controller card) := by
  cases controller <;> simp [Budget,used,resolve,seat] at h ⊢ <;> omega

theorem clock {s} (h : LifeClock s) (rest : List (Nat × Player)) (controller : Player) (card : Nat) :
    LifeClock (resolve s rest controller card) := by
  refine ⟨?_,h.2⟩
  intro p
  have bound := h.1 p
  simp only [resolve,seat,lifeCeiling,combatAllowance]
  split_ifs <;> exact bound

theorem draws {s} (h : TurnState.DrawBudget s) (rest : List (Nat × Player)) (controller : Player) (card : Nat) :
    TurnState.DrawBudget (resolve s rest controller card) := by
  have library : ∀ p, ((resolve s rest controller card).seats p).library = (s.seats p).library := by
    intro p
    simp only [resolve]
    split_ifs <;> rfl
  unfold TurnState.DrawBudget
  rw [library,library]
  exact h

end DeploymentResolveState
