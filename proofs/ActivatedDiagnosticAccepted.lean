import ActivatedDiagnosticActions

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDiagnosticAccepted
open ActivatedGlobal InterfaceMenu ActivatedDiagnosticBounds

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Valid g := by
  refine ⟨by rw [h.turn]; decide,?_⟩
  intro i
  have life := (h.seats i).life
  change g.seats.val[i.val].life.val = 20 at life
  rw [life]
  omega

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (action : Action)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (menu : Menu g actions.val) (member : action ∈ actions.val) :
    Game.apply g g.actor action ⦃ r => Valid r.2 ⦄ := by
  have health := ActivatedDiagnosticBounds.live decks g h live
  have room := ActivatedDrawClock.turn_bound g h.state.live.combat.turn.clock live
  have other_action (kind : Other action) : Game.apply g g.actor action ⦃ r => Valid r.2 ⦄ := by
    apply WP.spec_mono (ActivatedAcceptedEffect.accepted decks g h live action actions actual menu member)
    intro r effect
    exact other g r.2 health room action kind effect
  have declaration (phase : g.phase = .Mulligan) (m : Bool)
      (legal : m = true → (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7) :
      Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r => Valid r.2 ⦄ := by
    apply WP.spec_mono (OpeningInvariant.declaration_preserves (h.opening (Or.inl phase)) phase m legal)
    exact fun r result => opening decks r.2 result.2.1
  have bottom (phase : g.phase = .Bottom) (index : Usize)
      (legal : index.val < (OpeningRound.get g.seats (OpeningTransition.actorFin g.actor)).hand.length) :
      Game.apply g g.actor (.Bottom index) ⦃ r => Valid r.2 ⦄ := by
    apply WP.spec_mono (OpeningInvariant.bottom_preserves (h.opening (Or.inr phase)) phase index legal)
    exact fun r result => opening decks r.2 result.2.1
  by_cases concession : action = .Concede
  · subst action
    exact other_action trivial
  by_cases priority : InteractionInvariant.HasPriority g
  · have ordered := SpellLegalMenu.from_physical_inventory (playerDecks decks) g
      h.state.live.combat.turn.state.core.structural.inventory h.state.live.combat.turn.state.core.structural.identities h.state.live.combat.turn.state.core.structural.legacy h.state.live.combat.turn.state.core.structural.triggers_empty live priority
    rw [actual,WP.spec_ok] at ordered
    exact ActivatedDiagnosticBounds.priority_actions decks g h live priority action (by simpa only [ordered.2] using member)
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
      · simpa using declaration phase false (by simp)
      · apply declaration phase true
        intro _
        cases actor : g.actor <;> simpa [OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,
          TwoDeck.atPlayer,TwoDeck.player,actor] using limit
    · simp only [limit,↓reduceIte] at menu
      have offered : action = .Keep := by simpa [menu,concession] using member
      subst action
      simpa using declaration phase false (by simp)
  | Bottom =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have kind := ActivatedActionKinds.bottoms (DeploymentAPI.seat g).hand.length action (by rw [← menu]; exact member)
    rcases kind with concede | ⟨n,range,rfl⟩
    · exact False.elim (concession concede)
    · apply bottom phase (OpeningActions.index n)
      change (OpeningActions.index n).val < (DeploymentAPI.seat g).hand.length
      rw [DeploymentMenus.index_nat n (by omega)]
      exact range
  | Attack =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have offered : action ∈ CombatAPI.attackMenu g := by rw [← menu]; exact member
    rcases ActivatedActionKinds.attacks g action offered with rfl | concede | ⟨id,rfl⟩
    · exact other_action trivial
    · exact False.elim (concession concede)
    · exact other_action trivial
  | Block =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have offered : action ∈ CombatAPI.blockMenu g := by rw [← menu]; exact member
    rcases ActivatedActionKinds.blocks g action offered with rfl | concede | ⟨blocker,attacker,rfl⟩
    · exact other_action trivial
    · exact False.elim (concession concede)
    · exact other_action trivial
  | Damage =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    rcases ActivatedActionKinds.damage g actions.val menu action member with concede | ⟨attacker,rfl⟩ | ⟨attacker,blocker,rfl⟩
    · exact False.elim (concession concede)
    · exact assign_player decks g h live phase point attacker actions.val menu member
    · exact assign_blocker decks g h live phase point attacker blocker actions.val menu member
  | Cleanup =>
    simp only [Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    have kind := ActivatedActionKinds.discards (DeploymentAPI.seat g).hand.length action (by rw [← menu]; exact member)
    rcases kind with concede | ⟨n,range,rfl⟩
    · exact False.elim (concession concede)
    · exact other_action trivial

#print axioms accepted
end ActivatedDiagnosticAccepted
