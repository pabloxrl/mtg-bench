import SharedReadyAPI
import SharedOwnerWitness
import SharedSuccessorWitness

open Aeneas Aeneas.Std mtg_engine
namespace SharedAvailable
open SharedInterfaceMenu
noncomputable section

theorem ordinary_priority (g : Game) : Action.Pass ∈ SharedLegalMenu.menu g := by
  unfold SharedLegalMenu.menu
  split <;> simp [SharedGameMenu.priority,SharedMainMenu.menu]

theorem triggers (g : Game) (protocol : SharedProtocol.Valid g)
    (pending : TriggerOrder.owner g.triggers ≠ none) :
    ∃ a ∈ SharedTriggerOrdered.actions g g.actor, a ≠ Action.Concede := by
  have present : ∃ player, TriggerOrder.owner g.triggers = some player := by
    cases owner : TriggerOrder.owner g.triggers with
    | none => exact False.elim (pending owner)
    | some player => exact ⟨player,rfl⟩
  obtain ⟨player,owner⟩ := present
  obtain ⟨captured,member,controller⟩ := SharedOwnerWitness.exists_entry g.triggers player owner
  have actor := protocol.triggerActor player owner
  obtain ⟨n,inside,selected⟩ := List.getElem_of_mem member
  have lookup : g.triggers.pending.val[n]? = some captured := by
    simpa only [List.getElem?_eq_getElem inside] using congrArg some selected
  obtain ⟨a,choice,notConcede⟩ := SharedSuccessorWitness.ownedTriggerChoice g g.actor
    (InteractionTargetPool.targets g) n captured lookup (controller.trans actor.symm)
  refine ⟨a,?_,notConcede⟩
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨n,List.mem_range.mpr inside,choice⟩

theorem menu (decks : Fin 2 → cards.Deck) (g : Game) (before : SharedReadyAPI.Inv decks g)
    (live : g.outcome = none) (actions : List Action) (menu : Menu g actions) :
    ∃ a ∈ actions, a ≠ Action.Concede := by
  have state := before.live live
  by_cases pending : TriggerOrder.owner g.triggers ≠ none
  · simp only [Menu,live,Option.isSome_none,Bool.false_eq_true,↓reduceIte,if_pos pending] at menu
    rw [menu]
    exact triggers g state.state.protocol pending
  cases point : g.priority_point with
  | some p =>
    simp only [Menu,live,pending,point,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte] at menu
    exact ⟨.Pass,by rw [menu]; exact ordinary_priority g,by simp⟩
  | none =>
    cases phase : g.phase <;>
      simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    case Main1 | Main2 => exact ⟨.Pass,by rw [menu]; exact ordinary_priority g,by simp⟩
    case Mulligan =>
      refine ⟨.Keep,?_,by simp⟩
      rw [menu]
      split <;> simp
    case Attack => exact ⟨.FinishAttacks,by simp [menu,SharedAttackAPI.attackMenu],by simp⟩
    case Block => exact ⟨.FinishBlocks,by simp [menu,SharedBlockAPI.blockMenu],by simp⟩
    case Damage =>
      obtain ⟨i,pending⟩ := (before.ready live).damage phase point
      exact SharedSuccessorWitness.pendingDamageChoice g actions i pending menu
    case Bottom =>
      have opening := state.opening (Or.inr phase)
      have seat := opening.seats (OpeningTransition.actorFin g.actor)
      have stage := opening.stage
      simp only [OpeningInvariant.Stage,phase] at stage
      have balance := seat.balance
      have count := seat.count_le
      have positive : 0 < (DeploymentAPI.seat g).hand.length := by
        change 0 < (OpeningRound.get g.seats (OpeningTransition.actorFin g.actor)).hand.length
        omega
      refine ⟨.Bottom (OpeningActions.index 0),?_,by simp⟩
      simp [menu,OpeningActions.bottoms]
      exact ⟨0,positive,rfl⟩
    case Cleanup =>
      have large := (before.ready live).cleanup phase
      have actor := state.flow.activeActor point (Or.inr (Or.inr phase))
      have positive : 0 < (DeploymentAPI.seat g).hand.length := by
        rw [← DeploymentAPI.seat_at]
        simpa [InteractionCleanup.seatAt,actor] using (show 0 < (InteractionCleanup.seatAt g g.active).hand.length by omega)
      refine ⟨.Discard (OpeningActions.index 0),?_,by simp⟩
      simp [menu,TurnMenus.discards]
      exact ⟨0,positive,rfl⟩

#print axioms ordinary_priority
#print axioms triggers
#print axioms menu
end
end SharedAvailable
