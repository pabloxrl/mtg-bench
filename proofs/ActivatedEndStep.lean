import ActivatedCleanup
import ActivatedDrawClock

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedEndStep
open ActivatedWindowFrames

theorem cleanup_clock (g r : Game) (clock : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (point : g.priority_point ≠ some .Upkeep)
    (effect : InteractionCleanup.Effect g r) : ActivatedDrawClock.Bounded r := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · subst r; exact clock
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    apply ActivatedDrawClock.cleanup g _ clock live ht ?_ point rfl
    have zero := h0.library
    have one := h1.library
    have new := hr.library
    cases active : g.active <;>
      simp [ActivatedDrawClock.libraries,Foundation.other,OpeningTransition.actorIndex,
        TwoDeck.atPlayer,Array.set_val_eq,active] at zero one new ⊢
    all_goals simp only [new,zero,one]; exact le_refl _

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (clock : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (point : g.priority_point = some .EndStep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧
      ActivatedGameDomain.Domain decks r.2 ∧ ActivatedDrawClock.Bounded r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  apply InteractionPass.advances g actions
    (fun r => ActivatedGameDomain.Domain decks r ∧ ActivatedDrawClock.Bounded r) live actual
    (by simpa only [order] using member) (domain.core.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r valid => valid.1.core.structural.triggers_empty)
  intro pool zero
  let before : Game := {cleared g pool with phase := .Cleanup,priority_point := none}
  have beforeDomain : ActivatedGameDomain.Domain decks before := by
    apply reset decks g before domain empty (triggers := rfl)
    · rfl
    · rfl
    · rfl
    · exact ⟨domain.core.structural.protocol.active,fun _ => domain.core.structural.protocol.active⟩
    · exact ⟨domain.geometry.combat,domain.geometry.blockers⟩
    · exact cleared_pools g pool zero
  have beforeClock : ActivatedDrawClock.Bounded before :=
    ActivatedDrawClock.window g before clock live rfl (le_refl _) (by simp [point])
  have turn := ActivatedDrawClock.turn_bound before beforeClock live
  have boards : ∀ p, (InteractionCleanup.seatAt before p).board.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total decks before beforeDomain.core.structural.inventory p
    change (TwoDeck.atPlayer before.seats (TwoDeck.player p)).board.length ≤ 40
    omega
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedGameDomain.Domain decks r ∧ ActivatedDrawClock.Bounded r ⦄
  rw [InteractionBoundaries.end_step (cleared g pool) point]
  change Game.cleanup before ⦃ r => ActivatedGameDomain.Domain decks r ∧ ActivatedDrawClock.Bounded r ⦄
  apply WP.spec_mono (InteractionCleanup.cleanup before boards (by omega))
  intro r effect
  exact ⟨ActivatedCleanup.preserves decks before r beforeDomain empty (cleared_pools g pool zero) effect,
    cleanup_clock before r beforeClock live (by simp [before]) effect⟩

#print axioms cleanup_clock
#print axioms passes
end ActivatedEndStep
