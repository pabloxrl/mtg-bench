import AdvancedPending

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedPendingWitness
open AdvancedPending AdvancedSurvivors

/-- A runtime pending index supplies the eligible, living allocation witness
    required by the independent API-boundary invariant. -/
theorem witness {g : Game} {i : Usize} (hn : Next g (some i))
    (cards : ∀ p ∈ (board g g.active).val, p.card.val < 60) :
    ∃ c ∈ (TwoDeck.abstract g).combat, c.blockers ≠ [] ∧
      ∃ a ∈ ((TwoDeck.abstract g).seats (TwoDeck.abstract g).active).board,
        a.id = c.attacker ∧ TwoDeck.dealsDamage (TwoDeck.abstract g) a = true ∧
          c.assignedPlayer + c.assigned.sum < TwoDeck.combatPower a := by
  obtain ⟨hi,c,hc,hpend,_⟩ := hn
  unfold pending at hpend
  cases hf : (board g g.active).val.find? (fun p => p.id == c.attacker) with
  | none => simp [hf] at hpend
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hid : p.id = c.attacker := by simpa using List.find?_some hf
    simp only [hf,Option.any_some,Bool.and_eq_true,Bool.not_eq_true',
      List.isEmpty_eq_false_iff,decide_eq_true_eq] at hpend
    refine ⟨TwoDeck.combat c,List.mem_map.mpr ⟨c,List.mem_of_getElem? hc,rfl⟩,?_,
      TwoDeck.permanent p,List.mem_map.mpr ⟨p,hp,rfl⟩,?_,?_,?_⟩
    · simpa [TwoDeck.combat] using hpend.1.2
    · exact congrArg UScalar.val hid
    · rw [← AdvancedParticipation.eligible_abstract]
      exact hpend.1.1
    · simpa only [← PermanentPower.abstract p (cards p hp),TwoDeck.combat,CombatAllocation.total] using hpend.2

end AdvancedPendingWitness
