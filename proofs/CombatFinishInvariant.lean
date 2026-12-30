import AdvancedFinishInvariant
import CombatReadyState

open Aeneas Aeneas.Std mtg_engine

namespace CombatInvariant
open CombatSnapshot

theorem pending_witness {g i} (h : CombatPending.Domain g) (hn : CombatPending.Next g (some i)) :
    ∃ c ∈ (TwoDeck.abstract g).combat, c.blockers ≠ [] ∧
      ∃ a ∈ ((TwoDeck.abstract g).seats (TwoDeck.abstract g).active).board,
        a.id = c.attacker ∧ TwoDeck.dealsDamage (TwoDeck.abstract g) a = true ∧
          c.assignedPlayer + c.assigned.sum < TwoDeck.combatPower a :=
  AdvancedPendingWitness.witness ((CombatPending.next_equiv h (some i)).mp hn)
    (fun p hp => by have := h.active_cards p hp; omega)

theorem ready_game_valid {decks g i} (h : Inv decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none)
    (hn : CombatPending.Next (AdvancedGameDomain.prepare g) (some i)) :
    Inv decks (AdvancedGameDomain.prepare g) := by
  have hd := (domain h).phase_actor .Damage g.active
  have hw := pending_witness hd.toDomain hn
  have he : TwoDeck.abstract (AdvancedGameDomain.prepare g) = CombatState.ready (TwoDeck.abstract g) := rfl
  refine ⟨?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩
  · rw [he]
    apply CombatState.ready_valid h.valid (Or.inl (by simp [TwoDeck.abstract,TwoDeck.phase,hp]))
      (by simp [TwoDeck.abstract,point]) (by simpa [TwoDeck.abstract] using ho)
    exact hw
  · refine ⟨?_,h.clock.2⟩
    intro p
    have hl := h.clock.1 p
    simp [TwoDeck.lifeCeiling,TwoDeck.combatAllowance,TwoDeck.abstract,TwoDeck.phase,hp,point] at hl ⊢
    split_ifs <;> omega

@[step] theorem finish_blocks_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ :=
  AdvancedFinishInvariant.finish_blocks_valid h hp point ho

end CombatInvariant
