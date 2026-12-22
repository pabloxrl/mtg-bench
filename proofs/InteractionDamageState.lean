import CombatState
import TurnState

namespace InteractionDamageState
open TwoDeck

def outcome (seats : Player → Seat) : Option (Option Player × Loss) :=
  if (seats .one).life = 0 then some (if (seats .two).life = 0 then none else some .two,.life)
  else if (seats .two).life = 0 then some (some .one,.life) else none

def resolved (s : State) (seats : Player → Seat) (combat : List Combat) (rest : List (Nat × Player)) : State :=
  {s with
    seats,combat,stack := rest,stackTargets := s.stackTargets.dropLast, stackAbilities := s.stackAbilities.dropLast,
    actor := s.active,priorityActive := s.active,priorityHolder := s.active,priorityPassed := false,
    outcome := outcome seats}

theorem valid {decks s} (h : Valid decks s)
    (phase : s.phase ≠ .mulligan ∧ s.phase ≠ .bottom ∧ s.phase ≠ .cleanup)
    (priority : s.priorityPoint.isSome = true ∨ s.phase = .main1 ∨ s.phase = .main2)
    (seats : Player → Seat) (combat : List Combat) (rest : List (Nat × Player))
    (hs : ∀ p, seatValid (decks p) (seats p) ((rest.filter (fun spell => spell.2 == p)).map Prod.fst))
    (ids : (boardIds (resolved s seats combat rest)).Sublist (boardIds s))
    (stack : ∀ spell ∈ rest, spell.1 < 52 ∧ ¬land spell.1)
    (empty : (s.phase = .main1 ∨ s.phase = .main2 ∨ s.phase = .cleanup) → combat = [])
    (ha : (combat.map Combat.attacker).Nodup) (hb : (combat.flatMap Combat.blockers).Nodup)
    (he : ∀ c ∈ combat, CombatState.Entry (resolved s seats combat rest) c) :
    Valid decks (resolved s seats combat rest) := by
  have nodup := ids.nodup h.2.1
  have below : ∀ id ∈ boardIds (resolved s seats combat rest), id < s.nextId := by
    intro id member
    exact h.2.2.1 id (ids.subset member)
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  refine ⟨hs,nodup,below,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,stack,?_,empty,ha,hb,he,?_,?_⟩
  · simp [resolved,phase.1,phase.2.1]
  · simp [resolved,phase.1]
  · simp [resolved,phase.2.1]
  · intro hm hb
    exact ⟨(h14 hm hb).1,by simp [resolved,priority]⟩
  · intro closed
    change s.phase ≠ .main1 ∧ s.phase ≠ .main2 ∧ s.priorityPoint = none at closed
    rcases priority with priority | priority | priority
    · simp [closed.2.2] at priority
    · exact False.elim (closed.1 priority)
    · exact False.elim (closed.2.1 priority)
  · simp [resolved,phase.2.2]
  · intro damage point
    change s.phase = .damage at damage
    change s.priorityPoint = none at point
    rcases priority with priority | priority | priority
    · simp [point] at priority
    · simp [damage] at priority
    · simp [damage] at priority
  · by_cases zero : (seats .one).life = 0 <;> by_cases one : (seats .two).life = 0
    all_goals simp only [resolved,outcome,zero,one,↓reduceIte,other]
    · intro p; cases p <;> assumption
    · exact ⟨True.intro,Nat.pos_of_ne_zero one⟩
    · exact ⟨True.intro,Nat.pos_of_ne_zero zero⟩
    · intro p; cases p <;> exact Nat.pos_of_ne_zero (by assumption)

theorem clock {s seats combat rest} (h : LifeClock s)
    (life : ∀ p, (seats p).life ≤ (s.seats p).life) : LifeClock (resolved s seats combat rest) :=
  ⟨fun p => (life p).trans (h.1 p),h.2⟩

theorem draws {s seats combat rest} (h : TurnState.DrawBudget s) (live : s.outcome = none)
    (library : ∀ p, (seats p).library = (s.seats p).library) :
    TurnState.DrawBudget (resolved s seats combat rest) := by
  unfold TurnState.DrawBudget at h ⊢
  simp only [resolved,library,live,↓reduceIte] at h ⊢
  by_cases alive : outcome seats = none
  · by_cases upkeep : s.priorityPoint = some .upkeep <;>
      simp only [alive,upkeep,↓reduceIte] at h ⊢ <;> omega
  · simp only [alive,↓reduceIte]
    by_cases upkeep : s.priorityPoint = some .upkeep <;> simp only [upkeep,↓reduceIte] at h <;> omega

end InteractionDamageState
