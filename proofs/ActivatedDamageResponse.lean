import ActivatedFlowDiscard

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageResponse

def Required (g : Game) : Prop := g.phase ≠ .Damage ∨ InteractionInvariant.HasPriority g

theorem transition (g r : Game) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (step : InteractionCombatAdvance.Transition g r) : Required r → ActivatedAllocations.Zero r := by
  cases step with
  | pending _ _ =>
    intro required
    simp [Required,InteractionInvariant.HasPriority,point,phase] at required
  | terminal resolved _ effect _ =>
    intro _
    exact ActivatedAllocations.empty _ rfl
  | normal resolved pruned _ effect _ normal frame shape
  | early resolved pruned _ effect _ normal frame shape =>
    intro _
    exact ActivatedAllocations.pruned (AdvancedClock.nextStep resolved) _ resolved.combat.val shape

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ []) :
    Game.advance_damage g ⦃ r => Required r → ActivatedAllocations.Zero r ⦄ := by
  apply WP.spec_mono (ActivatedAdvanceDamage.advance decks g domain live allocations phase point snapshot)
  exact fun r h => transition g r phase point h.1

#print axioms transition
#print axioms advance
end ActivatedDamageResponse
