import ActivatedStageEffect
import ActivatedActionKinds

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAcceptedEffect
open ActivatedGlobal InterfaceMenu ActivatedActionSpec

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (action : Action)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (menu : Menu g actions.val) (member : action ∈ actions.val) :
    Game.apply g g.actor action ⦃ r => Effect g action r.2 ⦄ := by
  by_cases concession : action = .Concede
  · subst action
    exact ActivatedPriorityEffect.concede g live actions actual member
  by_cases priority : InteractionInvariant.HasPriority g
  · have ordered := SpellLegalMenu.from_physical_inventory (playerDecks decks) g
      h.state.live.combat.turn.state.core.structural.inventory h.state.live.combat.turn.state.core.structural.identities h.state.live.combat.turn.state.core.structural.legacy h.state.live.combat.turn.state.core.structural.triggers_empty live priority
    rw [actual,WP.spec_ok] at ordered
    apply WP.spec_mono (ActivatedPriorityEffect.accepted decks g h priority live action (by simpa only [ordered.2] using member))
    intro r result
    cases action <;> first | exact result | exact False.elim result
  have point : g.priority_point = none := by
    cases eq : g.priority_point with
    | none => rfl
    | some p => exact False.elim (priority (Or.inl (by simp [eq])))
  have hand : (DeploymentAPI.seat g).hand.length ≤ 40 := by
    have total := ActivatedInventory.seat_total (playerDecks decks) g h.state.live.combat.turn.state.core.structural.inventory g.actor
    rw [← DeploymentAPI.seat_at]
    omega
  cases phase : g.phase with
  | Main1 => exact False.elim (priority (Or.inr (Or.inl phase)))
  | Main2 => exact False.elim (priority (Or.inr (Or.inr phase)))
  | Mulligan =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    by_cases limit : (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7
    · simp only [limit,↓reduceIte] at menu
      have offered : action = .Keep ∨ action = .Mulligan := by simpa [menu,concession] using member
      rcases offered with rfl | rfl
      · apply WP.spec_mono (OpeningExact.declaration_complete (h.opening (Or.inl phase)) phase false (by simp))
        rintro r ⟨_,_,_,effect,exact⟩
        exact ⟨effect,exact⟩
      · apply WP.spec_mono (OpeningExact.declaration_complete (h.opening (Or.inl phase)) phase true ?_)
        · rintro r ⟨_,_,_,effect,exact⟩
          exact ⟨effect,exact⟩
        intro _
        cases actor : g.actor <;> simpa [OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,
          TwoDeck.atPlayer,TwoDeck.player,actor] using limit
    · simp only [limit,↓reduceIte] at menu
      have offered : action = .Keep := by simpa [menu,concession] using member
      subst action
      apply WP.spec_mono (OpeningExact.declaration_complete (h.opening (Or.inl phase)) phase false (by simp))
      rintro r ⟨_,_,_,effect,exact⟩
      exact ⟨effect,exact⟩
  | Bottom =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have kind := ActivatedActionKinds.bottoms (DeploymentAPI.seat g).hand.length action (by rw [← menu]; exact member)
    rcases kind with concede | ⟨n,range,rfl⟩
    · exact False.elim (concession concede)
    · apply WP.spec_mono (OpeningAPI.bottom_valid (h.opening (Or.inr phase)) phase (OpeningActions.index n) ?_)
      · exact fun r result => result.2.2.2
      change (OpeningActions.index n).val < (DeploymentAPI.seat g).hand.length
      rw [DeploymentMenus.index_nat n (by omega)]
      exact range
  | Attack =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have offered : action ∈ CombatAPI.attackMenu g := by rw [← menu]; exact member
    rcases ActivatedActionKinds.attacks g action offered with rfl | concede | ⟨id,rfl⟩
    · apply WP.spec_mono (CombatAPI.finish_attacks g (ActivatedAttack.attack_domain (playerDecks decks) g h.state.live.combat.turn live phase point))
      exact fun r result => result.2
    · exact False.elim (concession concede)
    · apply WP.spec_mono (CombatAPI.attack g (ActivatedAttack.attack_domain (playerDecks decks) g h.state.live.combat.turn live phase point)
        id h.state.live.combat.turn.state.geometry.combat offered)
      exact fun r result => result.2
  | Block =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have offered : action ∈ CombatAPI.blockMenu g := by rw [← menu]; exact member
    rcases ActivatedActionKinds.blocks g action offered with rfl | concede | ⟨blocker,attacker,rfl⟩
    · apply WP.spec_mono (CombatAPI.finish_blocks g (ActivatedBlock.block_domain (playerDecks decks) g h.state.live.combat.turn h.state.live.combat.combat live phase point))
      exact fun r result => result.2
    · exact False.elim (concession concede)
    · apply WP.spec_mono (CombatAPI.block g (ActivatedBlock.block_domain (playerDecks decks) g h.state.live.combat.turn h.state.live.combat.combat live phase point)
        blocker attacker offered)
      exact fun r result => result.2
  | Damage =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    rcases ActivatedActionKinds.damage g actions.val menu action member with concede | ⟨attacker,rfl⟩ | ⟨attacker,blocker,rfl⟩
    · exact False.elim (concession concede)
    · exact ActivatedStageEffect.assign_player decks g h live phase point attacker actions.val menu member
    · exact ActivatedStageEffect.assign_blocker decks g h live phase point attacker blocker actions.val menu member
  | Cleanup =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have kind := ActivatedActionKinds.discards (DeploymentAPI.seat g).hand.length action (by rw [← menu]; exact member)
    rcases kind with concede | ⟨n,range,rfl⟩
    · exact False.elim (concession concede)
    · apply ActivatedStageEffect.discard decks g h live phase point (OpeningActions.index n)
      rw [DeploymentAPI.activation_seat]
      rw [DeploymentMenus.index_nat n (by omega)]
      exact range

#print axioms accepted
end ActivatedAcceptedEffect
