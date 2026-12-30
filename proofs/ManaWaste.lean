import ManaWasteBoundary

open Aeneas Aeneas.Std mtg_engine
namespace ManaWaste
open ManaOrder ManaWasteBoundary

theorem trans {g h k} (a : State g h) (b : State h k) : State g k := by
  constructor
  · exact a.actor.trans b.actor
  · exact a.active.trans b.active
  · exact a.turn.trans b.turn
  · exact a.phase.trans b.phase
  · exact a.rng.trans b.rng
  · exact a.nextId.trans b.nextId
  · exact a.land.trans b.land
  · exact a.combat.trans b.combat
  · exact a.kept.trans b.kept
  · exact a.declarations.trans b.declarations
  · exact a.mulligans.trans b.mulligans
  · exact a.bottom.trans b.bottom
  · exact a.outcome.trans b.outcome
  · intro p; exact (a.life p).trans (b.life p)
  · intro p; exact (a.hand p).trans (b.hand p)
  · intro p; exact (a.library p).trans (b.library p)
  · intro p; exact (a.graveyard p).trans (b.graveyard p)
  · intro p; exact ⟨(a.boards p).1.trans (b.boards p).1,(a.boards p).2.trans (b.boards p).2⟩
  · intro p; exact ⟨(a.colors p).1.trans (b.colors p).1,fun color => (a.colors p).2 color |>.trans ((b.colors p).2 color)⟩
  · exact a.first_step.trans b.first_step
  · exact a.early.trans b.early
  · exact a.priority_point.trans b.priority_point
  · exact a.priority.trans b.priority
  · exact a.mana.trans b.mana
  · exact a.stack.trans b.stack
  · exact a.triggers.trans b.triggers

theorem pools {g h} (e : State g h) (mana : Array interaction.ManaPool 2#usize) :
    State {g with mana} {h with mana} := {e with mana := rfl}

/-- Actual source activations, in order, by their deciding player. -/
inductive Activations : Game → List U8 → Game → Prop where
  | nil (g) : Activations g [] g
  | cons {g id middle ids last} : Game.apply g g.actor (.ActivateMana id) = .ok (.Ok (),middle) →
      Activations middle ids last → Activations g (id::ids) last

/-- Offered sources construct real activation sequences; no alternative state
or successful runtime result is assumed when extending a sequence. -/
theorem offered {decks g} (h : InterfaceSafety.Domain decks g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (id : U8) (member : Action.ActivateMana id ∈ actions.val) :
    ∃ after, Activations g [id] after ∧ InterfaceSafety.Domain decks after := by
  obtain ⟨after,actual,effect,domain⟩ := ManaDeployment.exists_effect h actions menu id member
  exact ⟨after,.cons actual (.nil after),domain⟩

theorem batch {decks g ids r} (h : InterfaceSafety.Domain decks g)
    (fresh : g.priority.passed = false) (run : Activations g ids r) :
    InterfaceSafety.Domain decks r ∧ r.priority.passed = false ∧
      State {r with mana := g.mana} g := by
  induction run with
  | nil g => exact ⟨h,fresh,ManaOrderTransport.refl g⟩
  | @cons g id middle ids last actual tail ih =>
    have checked := Composition.step_refines h g.actor (.ActivateMana id)
    rw [actual,WP.spec_ok] at checked
    have effect : InteractionManaInvariant.Effect g id middle := checked.1.2.2 rfl
    have single := spent_source fresh effect
    have middleFresh : middle.priority.passed = false := by
      obtain ⟨n,source,next,lookup,identity,available,amounts,frame⟩ := effect
      rw [frame]
    obtain ⟨domain,lastFresh,related⟩ := ih checked.2 middleFresh
    exact ⟨domain,lastFresh,trans (pools related g.mana) single⟩

/-- Arbitrary actual extra activations followed by two empty-stack passes
produce a state dominated by passing without those activations. Every
successful later continuation has an actual corresponding typed log. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g past) ⦃ g =>
      InteractionInvariant.HasPriority g → g.outcome = none →
      g.priority.passed = false → g.stack.val = [] →
      ∀ ids activated, Activations g ids activated →
        ∃ wasted kept,
          Game.apply activated activated.actor .Pass = .ok (.Ok (),waiting activated) ∧
          Game.apply (waiting activated) (waiting activated).actor .Pass = .ok (.Ok (),wasted) ∧
          Game.apply g g.actor .Pass = .ok (.Ok (),waiting g) ∧
          Game.apply (waiting g) (waiting g).actor .Pass = .ok (.Ok (),kept) ∧
          State wasted kept ∧
          ∀ xs last, DecisionTrace.Execution wasted xs last →
            ∃ ys last', ManaBisim.Labels xs = ManaBisim.Labels ys ∧
              DecisionTrace.Execution kept ys last' ∧ State last last' ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy past)
  rintro g ⟨initial,init,history,h⟩ priority live fresh empty ids activated run
  obtain ⟨domain,activatedFresh,related⟩ := batch h fresh run
  have activatedPriority : InteractionInvariant.HasPriority activated := by
    simpa only [InteractionInvariant.HasPriority,← related.priority_point,← related.phase] using priority
  have activatedLive : activated.outcome = none := related.outcome.trans live
  have activatedEmpty : activated.stack.val = [] := by rw [related.stack]; exact empty
  obtain ⟨wasted,first,second,wastedDomain,wastedBoundary⟩ :=
    two_pass domain activatedPriority activatedLive activatedFresh activatedEmpty
  obtain ⟨kept,first',second',keptDomain,keptBoundary⟩ := two_pass h priority live fresh empty
  have waitingRelated := waiting_state related
  have normalizedBoundary := (boundary_pool (waiting activated) wasted g.mana).mpr wastedBoundary
  have relation : State wasted kept :=
    ManaOrderPriorityTransport.boundary waitingRelated normalizedBoundary keptBoundary
  refine ⟨wasted,kept,first,second,first',second',relation,?_⟩
  intro xs last execution
  obtain ⟨ys,last',labels,actual,relation,_,_⟩ :=
    ManaOrderTrace.successful relation wastedDomain keptDomain execution
  exact ⟨ys,last',labels,actual,relation⟩

end ManaWaste
