import SharedSafeDeclarations
import SharedActionKinds
import SharedGlobalMenu
import SharedSafeOrdinary
import SharedSafeTriggers
import SharedSafeFinish

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeAccepted
open SharedGlobal SharedInterfaceMenu

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (action : Action)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (menu : Menu g actions.val) (member : action ∈ actions.val) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  by_cases concession : action = .Concede
  · subst action
    exact SharedSafeOpening.concede decks g h live actions actual member
  by_cases pending : TriggerOrder.owner g.triggers ≠ none
  · have offered := SharedTriggerMenu.legal (playerDecks decks) g h.state.toState live
        (SharedProtocol.actor g h.state.protocol pending)
    rw [actual,WP.spec_ok] at offered
    rcases offered.2 action member with concede | owned
    · exact False.elim (concession concede)
    · cases action <;> simp only [SharedTriggerCaptureMenu.Owned] at owned
      all_goals try contradiction
      case PlaceTrigger index targets =>
        exact SharedSafeTriggers.places decks g index targets h pending live actions actual member
      case RemoveUnplaceableTrigger index =>
        exact SharedSafeTriggers.removes decks g index h pending live actions actual member
  by_cases priority : InteractionInvariant.HasPriority g
  · have batch := SharedInterfaceMenu.empty g (by simpa using pending)
    have ordered := SharedLegalMenu.from_core (playerDecks decks) g h.state.toCore batch live priority
    rw [actual,WP.spec_ok] at ordered
    exact SharedSafeOrdinary.accepted decks g h live priority action actions actual member
      (by simpa only [ordered.2] using member)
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
      · simpa using SharedSafeOpening.declaration decks g h phase false (by simp)
      · apply SharedSafeOpening.declaration decks g h phase true
        intro _
        cases actor : g.actor <;> simpa [OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,
          TwoDeck.atPlayer,TwoDeck.player,actor] using limit
    · simp only [limit,↓reduceIte] at menu
      have offered : action = .Keep := by simpa [menu,concession] using member
      subst action
      simpa using SharedSafeOpening.declaration decks g h phase false (by simp)
  | Bottom =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have kind := SharedActionKinds.bottoms (DeploymentAPI.seat g).hand.length action (by rw [← menu]; exact member)
    rcases kind with concede | ⟨n,range,rfl⟩
    · exact False.elim (concession concede)
    · apply SharedSafeOpening.bottom decks g h phase (OpeningActions.index n)
      change (OpeningActions.index n).val < (DeploymentAPI.seat g).hand.length
      rw [DeploymentMenus.index_nat n (by omega)]
      exact range
  | Attack =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have offered : action ∈ SharedAttackAPI.attackMenu g := by rw [← menu]; exact member
    rcases SharedActionKinds.attacks g action offered with rfl | concede | ⟨id,rfl⟩
    · exact SharedSafeFinish.attacks decks g h live phase point
    · exact False.elim (concession concede)
    · exact SharedSafeDeclarations.attack decks g h live phase point id offered
  | Block =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have offered : action ∈ SharedBlockAPI.blockMenu g := by rw [← menu]; exact member
    rcases SharedActionKinds.blocks g action offered with rfl | concede | ⟨blocker,attacker,rfl⟩
    · exact SharedSafeFinish.blocks decks g h live phase point
    · exact False.elim (concession concede)
    · exact SharedSafeDeclarations.block decks g h live phase point blocker attacker offered
  | Damage =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    rcases SharedActionKinds.damage g actions.val menu action member with concede | ⟨attacker,rfl⟩ | ⟨attacker,blocker,rfl⟩
    · exact False.elim (concession concede)
    · exact SharedSafeDamage.player decks g h live phase point attacker actions actual member
    · exact SharedSafeDamage.blocker decks g h live phase point attacker blocker actions actual member
  | Cleanup =>
    simp only [Menu,live,pending,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have kind := SharedActionKinds.discards (DeploymentAPI.seat g).hand.length action (by rw [← menu]; exact member)
    rcases kind with concede | ⟨n,range,rfl⟩
    · exact False.elim (concession concede)
    · apply SharedSafeCleanup.discard decks g h live phase point (OpeningActions.index n)
      rw [DeploymentAPI.activation_seat]
      rw [DeploymentMenus.index_nat n (by omega)]
      exact range

#print axioms accepted
end SharedSafeAccepted
