import ActivatedHealthy

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedHealthy

theorem cleared (p : Permanent) (h : Object p) (card : p.card.val < 52) : Object (TurnSeats.cleared p) := by
  refine ⟨h.1,?_⟩
  rcases h.1 with land | positive
  · exact Or.inl land
  · right
    have base := (AdvancedPostSeat.toughness_facts p.card card).1
    simp only [TurnSeats.cleared,spells.Temporary.NONE]
    unfold PermanentToughness.effective PermanentToughness.printed
    cases token : p.token
    · simp [token,base]
      omega
    · simp [token]
      omega

theorem ready (p : Permanent) (h : Object p) : Object (TurnSeats.ready p) := h

theorem cleanup (g r : Game) (h : Valid g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52) (effect : InteractionCleanup.Effect g r) : Valid r := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · rw [effect]; exact h
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    have c0 : ∀ p ∈ s0.board.val, Object p := by
      intro p hp
      rw [h0.board] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact cleared q (h 0 q hq) (cards 0 q hq)
    have c1 : ∀ p ∈ s1.board.val, Object p := by
      intro p hp
      rw [h1.board] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact cleared q (h 1 q hq) (cards 1 q hq)
    have cr : ∀ p ∈ ready.board.val, Object p := by
      intro p hp
      rw [hr.board] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      apply ActivatedHealthy.ready
      split at hq <;> first | exact c0 q hq | exact c1 q hq
    intro i
    fin_cases i <;> cases ha : g.active
    all_goals simp [OpeningTransition.actorIndex,Foundation.other,Array.set_val_eq,ha]
    all_goals first | exact c0 | exact c1 | exact cr

#print axioms cleared
#print axioms cleanup
end ActivatedHealthy
