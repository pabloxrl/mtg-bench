import ActivatedCombatDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedLifeClock

/-- Only live states need reserve for a later lifelink addition. The existing
    two-step combat clock retains its allowance through response windows. -/
def Bounded (g : Game) : Prop := g.outcome = none → AdvancedClock.WindowValid g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Bounded g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h _
  apply InteractionCombatClock.from_legacy g
  apply AdvancedClock.initial g
  intro player
  cases player
  · exact (h.seats 0).life
  · exact (h.seats 1).life

theorem retained (g r : Game) (bounded : Bounded g) (live : g.outcome = none)
    (turn : r.turn = g.turn) (point : r.priority_point = g.priority_point)
    (phase : r.phase = g.phase) (first : r.first_damage_step = g.first_damage_step)
    (early : r.early_participants = g.early_participants)
    (life : ∀ i : Fin 2, r.seats.val[i.val].life.val ≤ g.seats.val[i.val].life.val) : Bounded r := by
  intro _ player
  have old := bounded live player
  have same : AdvancedClock.windowCeiling r = AdvancedClock.windowCeiling g := by
    simp only [AdvancedClock.windowCeiling,AdvancedClock.ceiling,turn,point,phase,first,early]
  rw [same]
  apply le_trans _ old
  cases player
  · exact life 0
  · exact life 1

theorem announced (g r : Game) (bounded : Bounded g) (live : g.outcome = none)
    (frame : ActivatedResourceFrames.Frame g r) : Bounded r :=
  retained g r bounded live frame.turn frame.point frame.phase frame.first frame.early
    (fun i => by rw [frame.life i])

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (bounded : Bounded g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Bounded r.2 ⦄ := by
  apply WP.spec_mono (ActivatedPriorityActions.accepted_nonpass decks g domain.state.core priority live action member notpass)
  exact fun r h => ⟨h.1,announced g r.2 bounded live h.2.2⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (bounded : Bounded g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Bounded r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.state.core.structural.inventory domain.state.core.structural.identities domain.state.core.structural.legacy domain.state.core.structural.triggers_empty live priority)
  rw [InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (domain.state.core.structural.protocol.owner priority) first,WP.spec_ok]
  exact ⟨rfl,retained g _ bounded live rfl rfl rfl rfl rfl (fun _ => le_refl _)⟩

#print axioms waiting
#print axioms initialized
#print axioms retained
#print axioms announces
end ActivatedLifeClock
