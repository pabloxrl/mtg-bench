import CombatState

namespace AdvancedBoundaryState
open TwoDeck

def damage (s : State) (seats : Player → Seat) (combat : List Combat)
    (first : Bool) (early : List Nat) : State :=
  {s with seats,combat,firstDamageStep := first,earlyParticipants := early,
          actor := s.active,phase := .damage,outcome := none}

/-- The structural damage boundary accepts only living, unique participants and
    an eligible attacker that still has a legal point to allocate. -/
theorem valid {decks s} (h : Valid decks s) (hp : s.phase = .block ∨ s.phase = .damage)
    (point : s.priorityPoint = none)
    (seats : Player → Seat) (combat : List Combat) (first : Bool) (early : List Nat)
    (hs : ∀ p, seatValid (decks p) (seats p))
    (hi : (boardIds (damage s seats combat first early)).Sublist (boardIds s))
    (ha : (combat.map Combat.attacker).Nodup)
    (hb : (combat.flatMap Combat.blockers).Nodup)
    (he : ∀ c ∈ combat, CombatState.Entry (damage s seats combat first early) c)
    (hpend : ∃ c ∈ combat, c.blockers ≠ [] ∧ ∃ a ∈ (seats s.active).board,
      a.id = c.attacker ∧ dealsDamage (damage s seats combat first early) a = true ∧
        c.assignedPlayer + c.assigned.sum < combatPower a)
    (hl : ∀ p, 0 < (seats p).life) : Valid decks (damage s seats combat first early) := by
  have hn := hi.nodup h.2.1
  have hid : ∀ id ∈ boardIds (damage s seats combat first early), id < s.nextId := by
    intro id hm
    exact h.2.2.1 id (hi.subset hm)
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have hsettled := (h14 (by rcases hp with hp | hp <;> simp [hp])
    (by rcases hp with hp | hp <;> simp [hp])).1
  have stack : s.stack = [] := h16 ⟨by rcases hp with hp | hp <;> simp [hp],
    by rcases hp with hp | hp <;> simp [hp], point⟩
  refine ⟨?_,hn,hid,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,h15,?_,?_,?_,?_,ha,hb,he,?_,hl⟩
  all_goals simp_all [damage,dealsDamage]

def priority (s : State) (seats : Player → Seat) (combat : List Combat)
    (first : Bool) (early : List Nat) (point : PriorityPoint) : State :=
  {damage s seats combat first early with priorityPoint := some point, priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

/-- A completed damage step opens priority even when there are no remaining
    allocations. Its structural invariant does not invent an allocation witness. -/
theorem priority_valid {decks s} (h : Valid decks s)
    (phase : s.phase = .block ∨ s.phase = .damage) (closed : s.priorityPoint = none)
    (seats : Player → Seat) (combat : List Combat) (first : Bool) (early : List Nat)
    (point : PriorityPoint) (hs : ∀ p, seatValid (decks p) (seats p))
    (hi : (boardIds (priority s seats combat first early point)).Sublist (boardIds s))
    (ha : (combat.map Combat.attacker).Nodup)
    (hb : (combat.flatMap Combat.blockers).Nodup)
    (he : ∀ c ∈ combat, CombatState.Entry (priority s seats combat first early point) c)
    (hl : ∀ p, 0 < (seats p).life) :
    Valid decks (priority s seats combat first early point) := by
  have hn := hi.nodup h.2.1
  have hid : ∀ id ∈ boardIds (priority s seats combat first early point), id < s.nextId := by
    intro id hm
    exact h.2.2.1 id (hi.subset hm)
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have settled := (h14 (by rcases phase with hp | hp <;> simp [hp])
    (by rcases phase with hp | hp <;> simp [hp])).1
  have stack : s.stack = [] := h16 ⟨by rcases phase with hp | hp <;> simp [hp],
    by rcases phase with hp | hp <;> simp [hp], closed⟩
  refine ⟨?_,hn,hid,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,?_,?_,?_,ha,hb,he,?_,hl⟩
  all_goals simp_all [priority,damage,dealsDamage]

theorem priority_valid_empty {decks s} (h : Valid decks s)
    (phase : s.phase = .block ∨ s.phase = .damage) (stack : s.stack = [])
    (seats : Player → Seat) (combat : List Combat) (first : Bool) (early : List Nat)
    (point : PriorityPoint) (hs : ∀ p, seatValid (decks p) (seats p))
    (hi : (boardIds (priority s seats combat first early point)).Sublist (boardIds s))
    (ha : (combat.map Combat.attacker).Nodup)
    (hb : (combat.flatMap Combat.blockers).Nodup)
    (he : ∀ c ∈ combat, CombatState.Entry (priority s seats combat first early point) c)
    (hl : ∀ p, 0 < (seats p).life) :
    Valid decks (priority s seats combat first early point) := by
  have hn := hi.nodup h.2.1
  have hid : ∀ id ∈ boardIds (priority s seats combat first early point), id < s.nextId := by
    intro id hm
    exact h.2.2.1 id (hi.subset hm)
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have settled := (h14 (by rcases phase with hp | hp <;> simp [hp])
    (by rcases phase with hp | hp <;> simp [hp])).1
  refine ⟨?_,hn,hid,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,?_,?_,?_,ha,hb,he,?_,hl⟩
  all_goals simp_all [priority,damage,dealsDamage]


def closedDamage (s : State) (seats : Player → Seat) (combat : List Combat)
    (first : Bool) (early : List Nat) : State :=
  {damage s seats combat first early with
    priorityPoint := none, priorityHolder := s.active, priorityPassed := false}

theorem closed_valid {decks s} (h : Valid decks s) (hp : s.phase = .block ∨ s.phase = .damage)
    (stack : s.stack = [])
    (seats : Player → Seat) (combat : List Combat) (first : Bool) (early : List Nat)
    (hs : ∀ p, seatValid (decks p) (seats p))
    (hi : (boardIds (closedDamage s seats combat first early)).Sublist (boardIds s))
    (ha : (combat.map Combat.attacker).Nodup)
    (hb : (combat.flatMap Combat.blockers).Nodup)
    (he : ∀ c ∈ combat, CombatState.Entry (closedDamage s seats combat first early) c)
    (hpend : ∃ c ∈ combat, c.blockers ≠ [] ∧ ∃ a ∈ (seats s.active).board,
      a.id = c.attacker ∧ dealsDamage (closedDamage s seats combat first early) a = true ∧
        c.assignedPlayer + c.assigned.sum < combatPower a)
    (hl : ∀ p, 0 < (seats p).life) : Valid decks (closedDamage s seats combat first early) := by
  have hn := hi.nodup h.2.1
  have hid : ∀ id ∈ boardIds (closedDamage s seats combat first early), id < s.nextId := by
    intro id hm
    exact h.2.2.1 id (hi.subset hm)
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have hsettled := (h14 (by rcases hp with hp | hp <;> simp [hp])
    (by rcases hp with hp | hp <;> simp [hp])).1
  refine ⟨?_,hn,hid,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,h15,?_,?_,?_,?_,ha,hb,he,?_,hl⟩
  all_goals simp_all [closedDamage,damage,dealsDamage]

end AdvancedBoundaryState
