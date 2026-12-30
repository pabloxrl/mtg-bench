import ManaExpanded

open Aeneas Aeneas.Std mtg_engine
namespace PrioritySpell

/-- Announcements use the actual typed cast, with its selected payment and
announced targets. The independent effect keeps the new object on the stack. -/
def Announce (g : Game) (action : Action) (after : Game) : Prop :=
  InteractionCastSelection.IsSpell action ∧ Composition.Effect g action after

abbrev Pending := StackSpell
abbrev Resolve := ActivatedResolveEffect.Effect

/-- Actual second-pass resolution consumes exactly the current LIFO object.
The checked resolver includes target revalidation, ordered effects and SBAs. -/
theorem top_resolution {decks g} (h : InterfaceSafety.Domain decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (passed : g.priority.passed = true) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ InterfaceSafety.Domain decks r.2 ∧
      ∃ resolved, Resolve (InteractionStack.popped g rest) spell resolved ∧
        r.2 = {resolved with actor := resolved.active} ⦄ := by
  obtain ⟨actions,actual,menu⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total _ _ h)
  apply WP.spec_mono (Composition.step_refines h g.actor .Pass)
  intro r spec
  have success := spec.1.1.mpr ⟨live,rfl,actions.val,menu,
    InteractionWaitInvariant.pass_member g live priority actions.val menu⟩
  have effect := spec.1.2.2 success
  have nonempty : g.stack.val ≠ [] := by rw [top]; simp
  simp only [Composition.Effect,ActivatedActionSpec.Effect,ActivatedPassEffect.Effect,passed,nonempty,↓reduceIte] at effect
  obtain ⟨rest',spell',resolved,stack,resolution,frame⟩ := effect
  have same := stack.trans top
  have spellSame : spell' = spell := by simpa using List.append_inj_right' same (by simp)
  subst spell'
  have restSame : rest' = rest := by
    apply alloc.vec.Vec.ext
    exact List.append_cancel_right same
  subst rest'
  exact ⟨success,spec.2,resolved,resolution,frame⟩

/-- Both casting forms enter the real stack. Every subsequent response is an
actual typed action, preserving initialized conditions and observation privacy.
Whenever two passes reach a top object, the actual resolver theorem applies. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks))) :
    Game.new seed decks ⦃ initial =>
      ∀ past g pools, ManaExpanded.Trace initial (fun _ => ⟨0,0,0⟩) past g pools →
        ∀ actor action, InteractionCastSelection.IsSpell action → ManaExpanded.Legal g pools actor action →
          Game.apply g actor action ⦃ r => r.1 = .Ok () ∧ Announce g action r.2 ∧
            ∀ responses last final, ManaExpanded.Trace r.2 (ManaGame.Projection r.2) responses last final →
              InterfaceReplay.replay r.2 (ManaExpanded.erase responses) = .ok last ∧
              Composition.History r.2 (ManaExpanded.erase responses) last ∧
              ManaExpanded.Budget last final ∧
              (∀ p a, ManaExpanded.Legal last final p a →
                ∃ after resources, ManaExpanded.Step last final (.act p a) after resources) ∧
              (∀ viewer, Game.observe last viewer ⦃ o => Composition.ObservationSpec last viewer o ⦄) ∧
              (InteractionInvariant.HasPriority last → last.outcome = none → last.priority.passed = true →
                ∀ rest spell, last.stack.val = rest.val ++ [spell] →
                  Game.apply last last.actor .Pass ⦃ result => result.1 = .Ok () ∧
                    ∃ resolved, Resolve (InteractionStack.popped last rest) spell resolved ∧
                      result.2 = {resolved with actor := resolved.active} ⦄) ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initial_refines seed decks legacy)
  rintro initial ⟨init,initialDomain⟩ past g pools trace actor action spell legal
  obtain ⟨domain,quiet,budget,replay⟩ := ManaExpanded.history initialDomain
    (InteractionResourceQuiet.initial_ready init) (ManaExpanded.initial_budget init) trace
  apply WP.spec_mono (WP.spec_and (Composition.step_refines domain actor action)
    (InteractionResourceQuiet.preserves_ready domain quiet actor action))
  rintro r ⟨spec,nextQuiet⟩
  have success := spec.1.1.mpr legal
  refine ⟨success,⟨spell,spec.1.2.2 success⟩,?_⟩
  intro responses last final responseTrace
  obtain ⟨lastDomain,lastQuiet,lastBudget,responseReplay⟩ :=
    ManaExpanded.history spec.2 nextQuiet (fun _ => rfl) responseTrace
  have history := Composition.history_refines spec.2 (ManaExpanded.erase responses)
  rw [responseReplay,WP.spec_ok] at history
  refine ⟨responseReplay,history.1,lastBudget,?_,?_,?_⟩
  · intro p a legal
    exact ManaExpanded.step_total lastDomain lastQuiet lastBudget legal
  · intro viewer
    exact Composition.observation_refines lastDomain viewer
  · intro priority live passed rest spell top
    apply WP.spec_mono (top_resolution lastDomain priority live passed rest spell top)
    rintro result ⟨ok,domain,resolution⟩
    exact ⟨ok,resolution⟩

end PrioritySpell
