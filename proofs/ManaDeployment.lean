import ManaTransport
import ActivatedCoreHistory

open Aeneas Aeneas.Std mtg_engine
namespace ManaDeployment
open ManaView ManaObservation

/-- Alternative legal sources are actual explicit mana actions, not synthetic
post-cast states produced by an automatic payment abstraction. -/
theorem same {decks g left right ga gb} (h : InterfaceSafety.Domain decks g)
    (matching : ManaSourceTransport.SourceMatch g left g right)
    (a : InteractionManaInvariant.Effect g left ga)
    (b : InteractionManaInvariant.Effect g right gb) : Same ga gb :=
  ManaSourceTransport.activation h (ManaTransport.refl g) matching a b

/-- Every offered source has a concrete accepted runtime transition with the
complete preserved API domain. -/
theorem exists_effect {decks g} (h : InterfaceSafety.Domain decks g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (id : U8) (member : Action.ActivateMana id ∈ actions.val) :
    ∃ after, Game.apply g g.actor (.ActivateMana id) = .ok (.Ok (),after) ∧
      InteractionManaInvariant.Effect g id after ∧ InterfaceSafety.Domain decks after := by
  have specified := ActivatedGlobalMenu.total _ _ h
  rw [menu,WP.spec_ok] at specified
  have live : g.outcome = none := by
    cases outcome : g.outcome with
    | none => rfl
    | some result => simp [InterfaceMenu.Menu,outcome] at specified; rw [specified] at member; simp at member
  obtain ⟨r,actual,step⟩ := InterfaceClone.returns (Composition.step_refines h g.actor (.ActivateMana id))
  have ok := step.1.1.mpr ⟨live,rfl,actions.val,specified,member⟩
  refine ⟨r.2,?_,step.1.2.2 ok,step.2⟩
  rw [actual]
  cases r with | mk result state => simp_all

theorem source_choices {decks g} (h : InterfaceSafety.Domain decks g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (left right : U8) (lm : Action.ActivateMana left ∈ actions.val)
    (rm : Action.ActivateMana right ∈ actions.val)
    (matching : ManaSourceTransport.SourceMatch g left g right) :
    (do let a ← Game.apply g g.actor (.ActivateMana left)
        let b ← Game.apply g g.actor (.ActivateMana right)
        .ok (a,b)) ⦃ r =>
      r.1.1 = .Ok () ∧ r.2.1 = .Ok () ∧ Same r.1.2 r.2.2 ∧
      InterfaceSafety.Domain decks r.1.2 ∧ InterfaceSafety.Domain decks r.2.2 ∧
      menu_view r.1.2 = menu_view r.2.2 ∧
      ∀ viewer, (do let o ← Game.observe r.1.2 viewer; .ok (project o)) =
        (do let o ← Game.observe r.2.2 viewer; .ok (project o)) ⦄ := by
  obtain ⟨a,actual,a_effect,a_domain⟩ := exists_effect h actions menu left lm
  obtain ⟨b,actual',b_effect,b_domain⟩ := exists_effect h actions menu right rm
  simp only [actual,actual',bind_ok,WP.spec_ok]
  have equivalent := same h matching a_effect b_effect
  exact ⟨True.intro,True.intro,equivalent,a_domain,b_domain,
    actual_menus equivalent a_domain b_domain,
    observations equivalent a_domain b_domain⟩

/-- Actual paid casting after corresponding source choices has the same result
under the comparison relation. The explicit payment is not inferred or hidden. -/
theorem cast_choices {decks g} (h : InterfaceSafety.Domain decks g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (left right : U8) (lm : Action.ActivateMana left ∈ actions.val)
    (rm : Action.ActivateMana right ∈ actions.val)
    (matching : ManaSourceTransport.SourceMatch g left g right) (i : Usize) (payment : interaction.ManaPool) :
    (do let a ← Game.apply g g.actor (.ActivateMana left)
        let b ← Game.apply g g.actor (.ActivateMana right)
        let c ← Game.apply a.2 g.actor (.CastPaid i payment)
        let d ← Game.apply b.2 g.actor (.CastPaid i payment)
        .ok (c,d)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ Same r.1.2 r.2.2 ⦄ := by
  obtain ⟨a,actual,a_effect,a_domain⟩ := exists_effect h actions menu left lm
  obtain ⟨b,actual',b_effect,b_domain⟩ := exists_effect h actions menu right rm
  simp only [actual,actual',bind_ok]
  exact ManaTransport.cast (same h matching a_effect b_effect) a_domain b_domain g.actor i payment

/-- Same-color source alternatives are concrete runtime calls after real initialization
and arbitrary typed histories. No alternative-state validity premise is supplied. -/
theorem initialized_complete (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ (actions : alloc.vec.Vec Action), Game.legal_actions g = .ok actions →
        ∀ left right, Action.ActivateMana left ∈ actions.val → Action.ActivateMana right ∈ actions.val →
          ManaSourceTransport.SourceMatch g left g right →
          (do let a ← Game.apply g g.actor (.ActivateMana left)
              let b ← Game.apply g g.actor (.ActivateMana right)
              .ok (a,b)) ⦃ r =>
            r.1.1 = .Ok () ∧ r.2.1 = .Ok () ∧ Same r.1.2 r.2.2 ∧
            InterfaceSafety.Domain (OpeningRound.get decks) r.1.2 ∧
            InterfaceSafety.Domain (OpeningRound.get decks) r.2.2 ∧
            menu_view r.1.2 = menu_view r.2.2 ∧
            ∀ viewer, (do let o ← Game.observe r.1.2 viewer; .ok (project o)) =
              (do let o ← Game.observe r.2.2 viewer; .ok (project o)) ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy xs)
  rintro g ⟨initial,init,history,domain⟩
  exact source_choices domain

/-- Initialized source-choice equivalence includes the following paid cast. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ (actions : alloc.vec.Vec Action), Game.legal_actions g = .ok actions →
        ∀ left right, Action.ActivateMana left ∈ actions.val → Action.ActivateMana right ∈ actions.val →
          ManaSourceTransport.SourceMatch g left g right →
          ∀ i payment,
          (do let a ← Game.apply g g.actor (.ActivateMana left)
              let b ← Game.apply g g.actor (.ActivateMana right)
              let c ← Game.apply a.2 g.actor (.CastPaid i payment)
              let d ← Game.apply b.2 g.actor (.CastPaid i payment)
              .ok (c,d)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ Same r.1.2 r.2.2 ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy xs)
  rintro g ⟨initial,init,history,domain⟩
  exact cast_choices domain


/-- Every pair of offered sources in an original monochrome composition still
    satisfies the strengthened source relation after arbitrary real history. -/
theorem initialized_monochrome (seed : U64) (decks : Array cards.Deck 2#usize)
    (mono : ∀ p : Fin 2, DeploymentInvariant.Monochrome (OpeningRound.get decks p))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ left right, ManaSourceTransport.SourceMatch g left g right ⦄ := by
  apply WP.spec_mono (ActivatedCoreHistory.initialized seed decks
    (fun p => (mono (OpeningTransition.actorFin p)).2.2) xs)
  rintro g ⟨domain,physical⟩ left right
  apply ManaSourceTransport.physical_monochrome physical
  exact mono (OpeningTransition.actorFin g.actor)

end ManaDeployment
