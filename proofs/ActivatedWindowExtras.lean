import ActivatedDamagePass
import InteractionControl
import ActivatedTurnWindows

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedWindowExtras

structure Extras (g : Game) : Prop where
  combat : ActivatedCombatMembership.Valid g
  life : ActivatedLifeClock.Bounded g
  tight : ActivatedTightDamage.Tight g
  zero : ActivatedAllocations.Zero g

theorem framed (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (seats : r.seats = g.seats) (active : r.active = g.active)
    (combat : r.combat = g.combat ∨ r.combat.val = [])
    (ceiling : AdvancedClock.windowCeiling g ≤ AdvancedClock.windowCeiling r) : Extras r := by
  have membership : ActivatedCombatMembership.Valid r := by
    rcases combat with same | empty
    · exact ActivatedCombatPost.same g r domain.state.live.combat.combat seats active same
    · exact ActivatedCombatMembership.empty r empty
  have zero : ActivatedAllocations.Zero r := by
    rcases combat with same | empty
    · exact ActivatedAllocations.frame g r domain.zero same
    · exact ActivatedAllocations.empty r empty
  refine ⟨membership,?_,?_,zero⟩
  · intro _ player
    have bound := le_trans (domain.state.live.life live player) ceiling
    simpa only [AdvancedResolve.seatAt,seats] using bound
  · simpa only [ActivatedTightDamage.Tight,seats] using domain.state.tight

theorem combine (decks : Player → cards.Deck) (g : Game)
    (turn : ActivatedTurnDomain.Domain decks g) (extras : Extras g) :
    ActivatedResponseDomain.Domain decks g :=
  ⟨⟨⟨⟨turn,extras.combat⟩,extras.life⟩,extras.tight⟩,extras.zero⟩

@[step] theorem simple (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (compatible : InteractionControl.Window g)
    (priority : InteractionInvariant.HasPriority g) (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Extras r.2 ⦄ := by
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions Extras live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r player valid => ⟨ActivatedCombatPost.same r {r with actor := player}
      valid.combat rfl rfl rfl,valid.life,valid.tight,valid.zero⟩)
  intro pool zero
  change Game.advance_priority_window (ActivatedWindowFrames.cleared g pool) ⦃ r => Extras r ⦄
  rcases window with point | point | point | point
  · simp only [Game.advance_priority_window,ActivatedWindowFrames.cleared,point,WP.spec_ok]
    apply framed decks g _ domain live
    · rfl
    · rfl
    · exact Or.inl rfl
    · have phase : g.phase = .Main1 := by simpa [InteractionControl.Window,point] using compatible
      simp [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,point,phase]
  · simp only [Game.advance_priority_window,ActivatedWindowFrames.cleared,point,WP.spec_ok]
    apply framed decks g _ domain live
    · rfl
    · rfl
    · exact Or.inl rfl
    · have phase : g.phase = .Attack := by simpa [InteractionControl.Window,point] using compatible
      simp [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,point,phase]
  · simp only [Game.advance_priority_window,ActivatedWindowFrames.cleared,point,Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
    apply framed decks g _ domain live
    · rfl
    · rfl
    · exact Or.inl rfl
    · simp [AdvancedClock.windowCeiling,point]
  · simp only [Game.advance_priority_window,ActivatedWindowFrames.cleared,point,Game.finish_combat,WP.spec_ok]
    apply framed decks g _ domain live
    · rfl
    · rfl
    · exact Or.inr rfl
    · simp [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,point]

@[step] theorem simple_domain (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (compatible : InteractionControl.Window g)
    (priority : InteractionInvariant.HasPriority g) (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedTurnWindows.simple decks g domain.state.live.combat.turn live priority member passed empty window)
    (simple decks g domain live compatible priority member passed empty window))
  exact fun r h => ⟨h.1.1,combine decks r.2 h.1.2 h.2.2⟩

#print axioms framed
#print axioms simple_domain
end ActivatedWindowExtras
