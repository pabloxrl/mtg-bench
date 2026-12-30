import ActivatedTightDamage

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTightPriority

structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  live : ActivatedLiveDomain.Domain decks g
  tight : ActivatedTightDamage.Tight g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (fun p => OpeningRound.get decks (OpeningTransition.actorFin p))) :
    Game.new seed decks ⦃ g => Domain (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (ActivatedLiveDomain.initialized seed decks legacy) (ActivatedTightDamage.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem activates (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have tight := ActivatedLegalBounds.board_preserves decks g id payment targets
    domain.live.combat.turn.state.core.structural (fun p => p.damage.val ≤ 24)
    (fun p tapped h => h) domain.tight live priority member
    (ActivatedPotential.capacity g domain.live.combat.turn.state.core.potential)
  apply WP.spec_mono (WP.spec_and
    (ActivatedLiveDomain.announces decks g domain.live priority live (.Activate id payment targets) member (by simp)) tight)
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have preserves := ActivatedLiveDomain.waiting decks g domain.live live priority member first
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.live.combat.turn.state.core.structural.inventory domain.live.combat.turn.state.core.structural.identities domain.live.combat.turn.state.core.structural.legacy domain.live.combat.turn.state.core.structural.triggers_empty live priority)
  have exact := InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (domain.live.combat.turn.state.core.structural.protocol.owner priority) first
  rw [exact,WP.spec_ok] at preserves ⊢
  exact ⟨preserves.1,preserves.2,domain.tight⟩

@[step] theorem rejected (decks : Player → cards.Deck) (g : Game) (action : Action)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (illegal : action ∉ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r =>
      r.1 = .Err (.IllegalAction action g.phase) ∧ r.2 = g ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedLiveDomain.rejected decks g action domain.live live priority illegal)
  intro r h
  exact ⟨h.1,h.2.1,h.2.1.symm ▸ domain⟩

theorem cast_frame (g r : Game) (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (tight : ActivatedTightDamage.Tight g) (effect : DeploymentAPI.CastEffect g i payment targets r) :
    ActivatedTightDamage.Tight r := by
  obtain ⟨hand,stack,next,_,_,_,rfl⟩ := effect
  intro j
  fin_cases j <;> cases actor : g.actor <;>
    simp [DeploymentAPI.seat,OpeningTransition.actorIndex,OpeningRound.get,
      OpeningTransition.actorFin,actor,Array.set_val_eq]
  all_goals first | exact tight 0 | exact tight 1

@[step] theorem paid (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (i : Usize) (payment : interaction.ManaPool)
    (member : Action.CastPaid i payment ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.CastPaid i payment) ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedLiveDomain.announces decks g domain.live priority live (.CastPaid i payment) member (by simp))
    (ActivatedCastLegal.paid decks g domain.live.combat.turn.state.core priority live i payment member))
  intro r h
  exact ⟨h.1.1,h.1.2,cast_frame g r.2 i payment .None domain.tight h.2.2.2⟩

#print axioms cast_frame
#print axioms paid
#print axioms initialized
#print axioms activates
#print axioms waiting
#print axioms rejected
end ActivatedTightPriority
