import SharedTriggerCaptureMenu
import SharedTargetPool
import TriggerOrder
import SharedStateCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedTriggerMenu
noncomputable section

/-- The selected captured registry has at most80 lifetime events and at most482
current target candidates. Every emitted choice identifies its captured owner. -/
@[step] theorem menu (g : Game) (player : Player)
    (owner : triggers.Batch.actor g.triggers = .ok (some player))
    (ready : SharedTargets.Ready g) (registry : SharedTriggerRegistry.Pending g)
    (pending : g.triggers.pending.length ≤ 80) :
    triggers.Game.trigger_actions g ⦃ r => r.length ≤ 38641 ∧
      ∀ a ∈ r.val, a = .Concede ∨ SharedTriggerCaptureMenu.Owned g player a ⦄ := by
  unfold triggers.Game.trigger_actions
  rw [owner]
  simp only [bind_ok]
  step with SharedTargetPool.game_catalog_refines g ready.bound ready.cards as ⟨candidates,targets⟩
  have bound : candidates.length ≤ 482 := by
    rw [alloc.vec.Vec.length,targets]
    exact SharedTargetPool.targets_bound g ready.bound
  have capture := SharedTriggerCaptureMenu.refines g player candidates ready registry bound pending
  unfold TriggerMenu.captureLoop at capture
  step with capture as ⟨actions,count,owned⟩
  have big : 38641 < Usize.max := by scalar_tac
  step as ⟨result,appended⟩
  refine ⟨?_,?_⟩
  · have length := congrArg List.length appended
    simp only [List.length_append,List.length_singleton] at length
    scalar_tac
  · intro a member
    rw [appended] at member
    rcases List.mem_append.mp member with prior | last
    · exact Or.inr (owned a prior)
    · exact Or.inl (List.mem_singleton.mp last)

@[step] theorem legal (decks : Player → cards.Deck) (g : Game)
    (before : SharedStateCore.Core decks g) (live : g.outcome = none)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor)) :
    Game.legal_actions g ⦃ r => r.length ≤ 38641 ∧
      ∀ a ∈ r.val, a = .Concede ∨ SharedTriggerCaptureMenu.Owned g g.actor a ⦄ := by
  have boards := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have ready : SharedTargets.Ready g := by
    refine ⟨boards,before.board,?_⟩
    intro i
    fin_cases i
    · exact InteractionIdentity.board_unique g before.resources.1 .One
    · exact InteractionIdentity.board_unique g before.resources.1 .Two
  have pending : g.triggers.pending.length ≤ 80 := by
    have bound := before.events
    simp only [EventCapacity.Budget,EventCapacity.remaining] at bound
    omega
  unfold Game.legal_actions
  simp only [live,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte,owner,
    bind_ok,Option.isSome_some]
  exact menu g g.actor owner ready before.pending pending

#print axioms menu
#print axioms legal
end
end SharedTriggerMenu
