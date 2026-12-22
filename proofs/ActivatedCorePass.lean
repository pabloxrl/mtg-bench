import ActivatedCoreDamagePass

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCorePass
open ActivatedGlobal

theorem projected {decks : Player → cards.Deck} {m : Result (core.result.Result Unit errors.ActionError × Game)}
    (h : m ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄) :
    m ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain decks r.2 ⦄ := by
  apply WP.spec_mono h
  exact fun r result => ⟨result.1,result.2.state.live.combat.turn.state.core⟩

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  have domain := response decks g h (Or.inr hasPriority)
  cases passed : g.priority.passed with
  | false => exact projected (ActivatedResponseDomain.waiting (playerDecks decks) g domain live hasPriority member passed)
  | true =>
    by_cases empty : g.stack.val = []
    · cases point : g.priority_point with
      | none =>
        have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
          simpa [InteractionInvariant.HasPriority,point] using hasPriority
        exact projected (ActivatedMainWindows.main (playerDecks decks) g domain live phase point member passed empty)
      | some window =>
        have compatible := h.flow.compatible.window
        cases window with
        | Upkeep =>
          have phase : g.phase = .Main1 := by simpa [InteractionControl.Window,point] using compatible
          exact projected (ActivatedUpkeepClosure.upkeep (playerDecks decks) g domain live phase point member passed empty)
        | Draw =>
          exact projected (ActivatedWindowExtras.simple_domain (playerDecks decks) g domain live h.flow.compatible.window hasPriority member passed empty (Or.inl point))
        | BeginningCombat =>
          exact projected (ActivatedWindowExtras.simple_domain (playerDecks decks) g domain live h.flow.compatible.window hasPriority member passed empty (Or.inr (Or.inl point)))
        | AfterAttackers =>
          have phase : g.phase = .Attack := by simpa [InteractionControl.Window,point] using compatible
          exact projected (ActivatedMainWindows.attackers (playerDecks decks) g domain live phase point member passed empty)
        | AfterBlockers =>
          have phase : g.phase = .Block := by simpa [InteractionControl.Window,point] using compatible
          exact ActivatedCoreDamagePass.blockers decks g h live phase point member passed empty
        | AfterFirstDamage =>
          have phase : g.phase = .Damage ∧ g.first_damage_step = false := by simpa [InteractionControl.Window,point] using compatible
          exact ActivatedCoreDamagePass.first_damage decks g h live phase.1 point member passed empty
        | AfterDamage =>
          exact projected (ActivatedWindowExtras.simple_domain (playerDecks decks) g domain live h.flow.compatible.window hasPriority member passed empty (Or.inr (Or.inr (Or.inl point))))
        | EndCombat =>
          exact projected (ActivatedWindowExtras.simple_domain (playerDecks decks) g domain live h.flow.compatible.window hasPriority member passed empty (Or.inr (Or.inr (Or.inr point))))
        | EndStep =>
          have phase : g.phase = .Main2 := by simpa [InteractionControl.Window,point] using compatible
          exact projected (ActivatedEndClosure.end_step (playerDecks decks) g domain live phase point h.flow.positive
            (h.flow.quiet (Or.inr (Or.inr (Or.inr (Or.inl phase))))) member passed empty)
    · exact projected (ActivatedResponseDomain.passes (playerDecks decks) g domain live hasPriority member passed
        (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty))

@[step] theorem priority_actions (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  by_cases pass : action = .Pass
  · subst action
    exact accepted decks g h live hasPriority member
  · apply WP.spec_mono (ActivatedPriorityActions.accepted_nonpass (playerDecks decks) g
      h.state.live.combat.turn.state.core hasPriority live action member pass)
    exact fun r result => ⟨result.1,result.2.1⟩

#print axioms accepted
#print axioms priority_actions
end ActivatedCorePass
