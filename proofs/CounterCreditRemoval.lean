import CounterCreditDeaths
import TriggerDeathRemoval

open Aeneas Aeneas.Std mtg_engine
namespace CounterCreditRemoval
noncomputable section

/-- Removing objects never increases the counters still on the battlefield. -/
theorem filtered (ps : List Permanent) (keep : Permanent → Bool) :
    ((ps.filter keep).map (fun p => p.plus_one_counters.val)).sum ≤
      (ps.map (fun p => p.plus_one_counters.val)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases h : keep p <;> simp [h] <;> omega

theorem credits (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) :
    CounterCapacity.remaining after = CounterCapacity.remaining g ∧
      CounterCapacity.used after ≤ CounterCapacity.used g := by
  obtain ⟨batch,s0,s1,pending,h0,h1,rfl⟩ := effect
  have one := CounterCreditDeaths.partition dt .One g.seats.val[0].board.val
  have two := CounterCreditDeaths.partition dt .Two g.seats.val[1].board.val
  constructor
  · simp only [CounterCapacity.remaining,CounterCapacity.seat,Array.set_val_eq]
    simp [h0.2.1,h0.2.2.1,h0.2.2.2.2,h1.2.1,h1.2.2.1,h1.2.2.2.2,pending,
      List.map_append,List.sum_append,CounterCreditDeaths.entries,TriggerDeathScan.entries] at one two ⊢
    omega
  · have zero := filtered g.seats.val[0].board.val (fun p => !AdvancedDeaths.dead dt p)
    have first := filtered g.seats.val[1].board.val (fun p => !AdvancedDeaths.dead dt p)
    simp [CounterCapacity.used,Array.set_val_eq,h0.2.2.2.2,h1.2.2.2.2,AdvancedDeaths.survivors]
    omega

@[step] theorem preserves (g : Game) (dt : Array Bool 240#usize)
    (ready : TriggerDeathRemoval.Ready g) (budget : CounterCapacity.Budget g) :
    triggers.Game.remove_lethal_with_triggers g dt ⦃ r =>
      TriggerDeathRemoval.Effect g r dt ∧ CounterCapacity.Budget r ⦄ := by
  apply WP.spec_mono (TriggerDeathRemoval.removes g dt ready.room ready.boards ready.graves ready.cards ready.identities ready.toughness)
  intro r effect
  have frame := credits g r dt effect
  refine ⟨effect,?_⟩
  unfold CounterCapacity.Budget at budget ⊢
  omega

#print axioms credits
#print axioms preserves
end
end CounterCreditRemoval
