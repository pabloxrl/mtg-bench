import DeploymentAPI
import SpellPhysical
import SpellCounterBound

open Aeneas Aeneas.Std mtg_engine
namespace DeploymentPlain

def Plain (g : Game) : Prop := SpellPhysical.Physical g ∧ SpellCounterBound.Bounded 0 g

theorem of_players (g : Game)
    (h : ∀ player, ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val,
      p.token = none ∧ p.plus_one_counters.val = 0) : Plain g := by
  constructor <;> intro i p hp <;> fin_cases i
  · exact (h .One p hp).1
  · exact (h .Two p hp).1
  · exact (h .One p hp).2.le
  · exact (h .Two p hp).2.le

theorem boards_eq {g r : Game} (h : Plain g)
    (same : ∀ i : Fin 2, r.seats.val[i.val].board = g.seats.val[i.val].board) : Plain r := by
  constructor <;> intro i p hp
  · rw [same i] at hp; exact h.1 i p hp
  · rw [same i] at hp; exact h.2 i p hp

def SeatPlain (s : Seat) : Prop := ∀ p ∈ s.board.val, p.token = none ∧ p.plus_one_counters.val = 0

theorem cleared {s r : Seat} (h : SeatPlain s) (effect : InteractionCleanup.Cleared s r) : SeatPlain r := by
  intro p hp
  rw [effect.board] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem readied {s r : Seat} (h : SeatPlain s) (effect : InteractionCleanup.Readied s r) : SeatPlain r := by
  intro p hp
  rw [effect.board] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem cleanup {g r : Game} (plain : Plain g) (effect : InteractionCleanup.Effect g r) : Plain r := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · rw [effect]; exact plain
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    have p0 := cleared (fun p hp => ⟨plain.1 0 p hp,Nat.eq_zero_of_le_zero (plain.2 0 p hp)⟩) h0
    have p1 := cleared (fun p hp => ⟨plain.1 1 p hp,Nat.eq_zero_of_le_zero (plain.2 1 p hp)⟩) h1
    have pr := readied (by split <;> assumption) hr
    apply of_players
    intro player
    cases player <;> cases active : g.active
    all_goals simp [OpeningTransition.actorIndex,Foundation.other,TwoDeck.player,TwoDeck.atPlayer,
      Array.set_val_eq,active]
    all_goals first | exact p0 | exact p1 | exact pr

theorem opening {decks g} (h : OpeningInvariant.Inv decks g) : Plain g := by
  constructor <;> intro i p hp
  all_goals
    have empty := (h.seats i).board
    simp only [OpeningRound.get] at empty
    simp [empty] at hp

theorem cast {g r i payment targets} (plain : Plain g)
    (effect : DeploymentAPI.CastEffect g i payment targets r) : Plain r := by
  obtain ⟨hand,stack,next,paid,remaining,stacked,rfl⟩ := effect
  constructor <;> intro j
  all_goals fin_cases j <;> cases actor : g.actor <;>
    simp [SpellPhysical.Physical,SpellCounterBound.Bounded,DeploymentAPI.seat,
      OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,actor,Array.set_val_eq]
  all_goals first | simpa using plain.1 0 | simpa using plain.1 1 | simpa using plain.2 0 | simpa using plain.2 1

theorem land {g r i land ids} (plain : Plain g)
    (effect : DeploymentAPI.Effect g i land ids r) : Plain r := by
  obtain ⟨_,_,hand,board,next,remaining,objects,nextId,rfl⟩ := effect
  have here : ∀ p ∈ (DeploymentAPI.seat g).board.val,
      p.token = none ∧ p.plus_one_counters.val ≤ 0 := by
    intro p hp
    cases actor : g.actor <;>
      simp [DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,actor] at hp
    · exact ⟨plain.1 0 p hp,plain.2 0 p hp⟩
    · exact ⟨plain.1 1 p hp,plain.2 1 p hp⟩
  have added : ∀ p ∈ board.val, p.token = none ∧ p.plus_one_counters.val ≤ 0 := by
    intro p hp
    rw [objects] at hp
    rcases List.mem_append.mp hp with old | new
    · exact here p old
    · simp only [List.mem_singleton] at new
      rw [new]
      simp [DeploymentAPI.entry]
  constructor <;> intro j
  all_goals fin_cases j <;> cases actor : g.actor <;>
    simp [SpellPhysical.Physical,SpellCounterBound.Bounded,DeploymentAPI.seat,
      OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,actor,Array.set_val_eq]
  all_goals first
    | exact fun p hp => (added p hp).1
    | exact fun p hp => Nat.eq_zero_of_le_zero (added p hp).2
    | simpa using plain.1 0 | simpa using plain.1 1
    | simpa using plain.2 0 | simpa using plain.2 1

#print axioms land
#print axioms cast
end DeploymentPlain
