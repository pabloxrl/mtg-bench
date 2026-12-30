import EventCreditDeaths
import TriggerDeathRemoval

open Aeneas Aeneas.Std mtg_engine
namespace EventCreditRemoval
noncomputable section

/-- Capturing and removing a dying physical object transfers its latent event
credit to one pending entry. Token removal creates no event credit. -/
theorem credits (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) :
    EventCapacity.remaining after = EventCapacity.remaining g := by
  obtain ⟨batch,s0,s1,pending,h0,h1,rfl⟩ := effect
  have one := EventCreditDeaths.partition dt .One g.seats.val[0].board.val
  have two := EventCreditDeaths.partition dt .Two g.seats.val[1].board.val
  simp only [EventCapacity.remaining,EventCapacity.seat,Array.set_val_eq]
  simp [h0.2.1,h0.2.2.1,h0.2.2.2.2,h1.2.1,h1.2.2.1,h1.2.2.2.2,pending,
    alloc.vec.Vec.length,EventCreditDeaths.entries,TriggerDeathScan.entries] at one two ⊢
  omega

@[step] theorem preserves (g : Game) (dt : Array Bool 240#usize)
    (ready : TriggerDeathRemoval.Ready g) (budget : EventCapacity.Budget g) :
    triggers.Game.remove_lethal_with_triggers g dt ⦃ r =>
      TriggerDeathRemoval.Effect g r dt ∧ EventCapacity.Budget r ⦄ := by
  apply WP.spec_mono (TriggerDeathRemoval.removes g dt ready.room ready.boards ready.graves ready.cards ready.identities ready.toughness)
  intro r effect
  exact ⟨effect,by unfold EventCapacity.Budget; rw [credits g r dt effect]; exact budget⟩

#print axioms credits
#print axioms preserves
end
end EventCreditRemoval
