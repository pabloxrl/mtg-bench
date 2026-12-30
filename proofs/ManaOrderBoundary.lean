import ManaOrderCleanup

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderBoundary
open ManaObservation ManaOrder

theorem phase {g h} (e : State g h) (p : Phase) : State {g with phase := p} {h with phase := p} :=
  {e with phase := rfl}

theorem concede {g h a b} (e : State g h)
    (ha : Composition.Effect g .Concede a) (hb : Composition.Effect h .Concede b) : State a b := by
  rw [ha,hb]
  exact {e with outcome := by simp only [e.actor]}

theorem opened {g h} (e : State g h) (point : PriorityPoint) :
    State (InteractionCombatAdvance.opened g point) (InteractionCombatAdvance.opened h point) :=
  {e with
    actor := e.active, priority_point := rfl,
    priority := by simp only [InteractionCombatAdvance.opened,e.active]}

theorem finish_attacks {g h a b} (e : State g h)
    (ha : Composition.Effect g .FinishAttacks a) (hb : Composition.Effect h .FinishAttacks b) : State a b := by
  rw [ha,hb]
  exact opened e .AfterAttackers

-- The actual two-pass transition is compared after combat and stack resolution
-- in ManaOrderPriorityTransport, which depends on the boundary helpers here.

theorem discarded {g h : Game} (e : State g h) (hand grave : alloc.vec.Vec cards.Card) :
    State (TurnAPI.discarded g hand grave) (TurnAPI.discarded h hand grave) := by
  constructor
  · exact e.actor
  · exact e.active
  · exact e.turn
  · exact e.phase
  · exact e.rng
  · exact e.nextId
  · exact e.land
  · exact e.combat
  · exact e.kept
  · exact e.declarations
  · exact e.mulligans
  · exact e.bottom
  · exact e.outcome
  all_goals try exact e.first_step
  all_goals try exact e.early
  all_goals try exact e.priority_point
  all_goals try exact e.priority
  all_goals try exact e.mana
  all_goals try exact e.stack
  all_goals try exact e.triggers
  all_goals
    intro p
    have hl := e.life p
    have hh := e.hand p
    have hlib := e.library p
    have hgrave := e.graveyard p
    have hb := e.boards p
    have colors := e.colors p
    have ha := e.actor
    cases hgactor : g.actor <;> cases hhactor : h.actor <;> cases p <;>
      simp_all [TurnAPI.discarded,TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,TwoDeck.player,TwoDeck.atPlayer,
        OpeningTransition.actorIndex,Array.set_val_eq,DeploymentAPI.seat,
        OpeningRound.get,OpeningTransition.actorFin,Covers]

theorem discard {g h a b i} (e : State g h)
    (ha : Composition.Effect g (.Discard i) a) (hb : Composition.Effect h (.Discard i) b) : State a b := by
  obtain ⟨hand,grave,hh,hgrave,ha⟩ := ha
  obtain ⟨hand',grave',hh',hgrave',hb⟩ := hb
  have hhand : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
    rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
    exact e.hand g.actor
  have hg : (DeploymentAPI.seat g).graveyard = (DeploymentAPI.seat h).graveyard := by
    rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
    exact e.graveyard g.actor
  have hehand : hand = hand' := by apply alloc.vec.Vec.ext; rw [hh,hh',hhand]
  have hegrave : grave = grave' := by apply alloc.vec.Vec.ext; rw [hgrave,hgrave',hhand,hg]
  subst hand' grave'
  exact ManaOrderCleanup.cleanup (discarded e hand grave) ha hb

end ManaOrderBoundary
