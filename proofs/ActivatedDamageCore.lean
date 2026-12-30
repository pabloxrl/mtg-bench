import ActivatedCoreFrame

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageCore
open ActivatedGlobal InteractionCombatAdvance

/-- Physical resources remain valid after lethal combat as well as continuing
    combat; terminal absorption does not discard the diagnostic evidence. -/
theorem transition (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedTightPriority.Domain decks g)
    (holder : g.priority.holder = g.active)
    (step : Transition g r) : ActivatedInvariant.Domain decks r := by
  cases step with
  | pending => exact domain.live.combat.turn.state.core
  | terminal resolved pending effect over =>
    have base := ActivatedCombatState.core decks g resolved domain effect
    have frame := AdvancedEffectFacts.frame effect
    apply ActivatedCoreFrame.preserves decks resolved (finished resolved) base rfl rfl rfl rfl rfl
    constructor
    · exact base.structural.protocol.active
    · intro _
      change resolved.priority.holder = resolved.active
      rw [frame]
      exact holder
  | normal resolved pruned pending effect alive normal frame shape
  | early resolved pruned pending effect alive normal frame shape =>
    have base := ActivatedCombatState.core decks g resolved domain effect
    rw [frame]
    apply ActivatedCoreFrame.preserves decks resolved _ base
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨rfl,fun _ => rfl⟩

@[step] theorem advance (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = none) :
    Game.advance_damage g ⦃ r => ActivatedInvariant.Domain (playerDecks decks) r ⦄ := by
  apply WP.spec_mono (ActivatedAdvanceDamage.advance (playerDecks decks) g h.state live h.allocations phase point h.flow.snapshot)
  intro r result
  apply transition (playerDecks decks) g r h.state ?_ result.1
  rw [h.flow.compatible.closed point (Or.inr (Or.inr (Or.inl phase)))]

@[step] theorem assigned (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (sum : face.val + CombatAllocation.total xs.val ≤ CombatPending.attackPower g c.attacker) :
    Game.advance_damage (ActivatedAllocationFrame.allocated g i c xs face) ⦃ r => ActivatedInvariant.Domain (playerDecks decks) r ⦄ :=
  advance decks _ (ActivatedGlobalDamage.allocated decks g h live phase point i c selected xs face length sum) live phase point

#print axioms transition
#print axioms advance
#print axioms assigned
end ActivatedDamageCore
