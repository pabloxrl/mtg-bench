import SharedReadyWindow
import SharedReadyPass
import SharedReadyOpening
import SharedReadyDeclarations
import SharedReadyAllocation
import SharedDiscardReady

open Aeneas Aeneas.Std mtg_engine
namespace SharedReadyAccepted
open SharedGlobal SharedInterfaceMenu
noncomputable section

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (action : Action)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (menu : Menu g actions.val) (member : action ∈ actions.val) (concession : action ≠ .Concede) :
    Game.apply g g.actor action ⦃ r => r.2.outcome = none → SharedDecisionReady.Ready r.2 ⦄ := by
  by_cases pending : TriggerOrder.owner g.triggers ≠ none
  · apply WP.spec_mono (SharedReadyWindow.accepted decks g h live action actions actual member ⟨concession,Or.inl pending⟩)
    exact fun r ready alive => ready alive
  by_cases priority : InteractionInvariant.HasPriority g
  · by_cases pass : action = .Pass
    · subst action
      exact SharedReadyPass.accepted decks g h live priority actions actual member
    · apply WP.spec_mono (SharedReadyWindow.accepted decks g h live action actions actual member
        ⟨concession,Or.inr ⟨priority,fun equal => False.elim (pass equal)⟩⟩)
      exact fun r ready alive => ready alive
  have point : g.priority_point = none := by
    cases eq : g.priority_point with
    | none => rfl
    | some p => exact False.elim (priority (Or.inl (by simp [eq])))
  have hand : (DeploymentAPI.seat g).hand.length ≤ 40 := by
    have total := SharedInventory.total (playerDecks decks) g h.state.inventory g.actor
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
    rw [← DeploymentAPI.seat_at]
    change (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.val.length ≤ 40
    omega
  cases phase : g.phase with
  | Main1 => exact False.elim (priority (Or.inr (Or.inl phase)))
  | Main2 => exact False.elim (priority (Or.inr (Or.inr phase)))
  | Mulligan =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    by_cases limit : (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7
    · simp only [limit,↓reduceIte] at menu
      have offered : action = .Keep ∨ action = .Mulligan := by simpa [menu,concession] using member
      rcases offered with rfl | rfl
      · simpa using SharedReadyOpening.accepted decks g h phase false (by simp)
      · apply SharedReadyOpening.accepted decks g h phase true
        intro _
        cases actor : g.actor <;> simpa [OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,
          TwoDeck.atPlayer,TwoDeck.player,actor] using limit
    · simp only [limit,↓reduceIte] at menu
      have offered : action = .Keep := by simpa [menu,concession] using member
      subst action
      simpa using SharedReadyOpening.accepted decks g h phase false (by simp)
  | Bottom =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have kind := SharedActionKinds.bottoms (DeploymentAPI.seat g).hand.length action (by rw [← menu]; exact member)
    rcases kind with concede | ⟨n,range,rfl⟩
    · exact False.elim (concession concede)
    · apply SharedReadyOpening.bottom decks g h phase (OpeningActions.index n)
      change (OpeningActions.index n).val < (DeploymentAPI.seat g).hand.length
      rw [DeploymentMenus.index_nat n (by omega)]
      exact range
  | Attack =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have offered : action ∈ SharedAttackAPI.attackMenu g := by rw [← menu]; exact member
    rcases SharedActionKinds.attacks g action offered with rfl | concede | ⟨id,rfl⟩
    · apply WP.spec_mono (SharedReadyDeclarations.finish_attacks decks g h live phase point)
      exact fun r ready _ => ready
    · exact False.elim (concession concede)
    · apply WP.spec_mono (SharedReadyDeclarations.attack decks g h live phase point id offered)
      exact fun r ready _ => ready
  | Block =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have offered : action ∈ SharedBlockAPI.blockMenu g := by rw [← menu]; exact member
    rcases SharedActionKinds.blocks g action offered with rfl | concede | ⟨blocker,attacker,rfl⟩
    · apply WP.spec_mono (SharedReadyDeclarations.finish_blocks decks g h live phase point)
      exact fun r ready _ => ready
    · exact False.elim (concession concede)
    · apply WP.spec_mono (SharedReadyDeclarations.block decks g h live phase point blocker attacker offered)
      exact fun r ready _ => ready
  | Damage =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    rcases SharedActionKinds.damage g actions.val menu action member with concede | ⟨attacker,rfl⟩ | ⟨attacker,blocker,rfl⟩
    · exact False.elim (concession concede)
    · apply WP.spec_mono (SharedReadyAllocation.player decks g h live phase point attacker actions actual member)
      exact fun r ready _ => ready.2
    · apply WP.spec_mono (SharedReadyAllocation.blocker decks g h live phase point attacker blocker actions actual member)
      exact fun r ready _ => ready.2
  | Cleanup =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have kind := SharedActionKinds.discards (DeploymentAPI.seat g).hand.length action (by rw [← menu]; exact member)
    rcases kind with concede | ⟨n,range,rfl⟩
    · exact False.elim (concession concede)
    · have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
      apply WP.spec_mono (SharedDiscardReady.discard (playerDecks decks) g h.state h.flow live phase point h.flow.positive
        (h.pending noPriority) (h.flow.stack noPriority) (h.flow.mana noPriority)
        (OpeningActions.index n) ?_)
      · exact fun r ready _ => ready.2
      · rw [DeploymentAPI.activation_seat]
        rw [DeploymentMenus.index_nat n (by omega)]
        exact range

#print axioms accepted
end
end SharedReadyAccepted
