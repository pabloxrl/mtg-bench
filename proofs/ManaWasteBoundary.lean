import ManaOrderTrace

open Aeneas Aeneas.Std mtg_engine
namespace ManaWasteBoundary
open ManaOrder ManaObservation

/-- Every empty-stack boundary overwrites both pools before advancing rules. -/
theorem boundary_pool (g r : Game) (pools : Array interaction.ManaPool 2#usize) :
    InteractionPassEffect.Boundary {g with mana := pools} r ↔ InteractionPassEffect.Boundary g r := by
  cases point : g.priority_point with
  | none =>
    simp only [InteractionPassEffect.Boundary,point]
    split <;> rfl
  | some p =>
    cases p <;> simp only [InteractionPassEffect.Boundary,point]
    all_goals first | rfl | split <;> rfl

def waiting (g : Game) : Game :=
  {g with
    actor := InteractionPriority.other g.actor,
    priority := {g.priority with holder := InteractionPriority.other g.actor,passed := true}}

theorem waiting_state {g h} (e : State g h) : State (waiting g) (waiting h) :=
  {e with
    actor := congrArg InteractionPriority.other e.actor,
    priority := by simp only [waiting,e.priority,e.actor]}

/-- Two actual accepted passes advance one boundary from a fresh empty-stack
window. Complete API conditions are obtained from each actual call. -/
theorem two_pass {decks g} (h : InterfaceSafety.Domain decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (fresh : g.priority.passed = false) (empty : g.stack.val = []) :
    ∃ after, Game.apply g g.actor .Pass = .ok (.Ok (),waiting g) ∧
      Game.apply (waiting g) (waiting g).actor .Pass = .ok (.Ok (),after) ∧
      InterfaceSafety.Domain decks after ∧ InteractionPassEffect.Boundary (waiting g) after := by
  obtain ⟨actions,actual,menu⟩ := InterfaceClone.returns (InterfaceMenu.total h.state.toInv)
  obtain ⟨first,firstActual,firstSpec⟩ := InterfaceClone.returns (Composition.step_refines h g.actor .Pass)
  have firstOk := firstSpec.1.1.mpr ⟨live,rfl,actions.val,menu,
    InteractionWaitInvariant.pass_member g live priority actions.val menu⟩
  have firstFrame := firstSpec.1.2.2 firstOk
  have frame : first.2 = waiting g := by
    simpa only [Composition.Effect,InteractionPassEffect.Effect,fresh,Bool.false_eq_true,↓reduceIte,waiting] using firstFrame
  have domain : InterfaceSafety.Domain decks (waiting g) := frame ▸ firstSpec.2
  have firstCall : Game.apply g g.actor .Pass = .ok (.Ok (),waiting g) := by
    rw [firstActual,← frame]
    cases first; simp_all
  have waitingPriority : InteractionInvariant.HasPriority (waiting g) := priority
  have waitingLive : (waiting g).outcome = none := live
  obtain ⟨actions',actual',menu'⟩ := InterfaceClone.returns (InterfaceMenu.total domain.state.toInv)
  obtain ⟨second,secondActual,secondSpec⟩ := InterfaceClone.returns
    (Composition.step_refines domain (waiting g).actor .Pass)
  have secondOk := secondSpec.1.1.mpr ⟨waitingLive,rfl,actions'.val,menu',
    InteractionWaitInvariant.pass_member _ waitingLive waitingPriority actions'.val menu'⟩
  refine ⟨second.2,firstCall,?_,secondSpec.2,?_⟩
  · rw [secondActual]; cases second; simp_all
  · have effect := secondSpec.1.2.2 secondOk
    simpa only [Composition.Effect,InteractionPassEffect.Effect,waiting,empty,↓reduceIte] using effect

/-- A real activation consumes an eligible source. Once its floating mana is
forgotten at the next boundary, the remaining ready budget is dominated by the
state that did not activate it. All other fields are retained exactly. -/
theorem spent_source {g id r} (fresh : g.priority.passed = false)
    (effect : InteractionManaInvariant.Effect g id r) : State {r with mana := g.mana} g := by
  obtain ⟨n,source,next,lookup,identity,available,amounts,frame⟩ := effect
  have bound := (List.getElem?_eq_some_iff.mp lookup).1
  have eligible : Mana.availableAt (InteractionActivation.seat g).board.val n.val = true := by
    change Option.any Mana.available ((InteractionActivation.seat g).board.val[n.val]?) = true
    rw [lookup]
    exact ((InteractionDecisionProjection.available_iff _ _).mp available).1
  have selected : ∀ i ∈ [n.val], i < (InteractionActivation.seat g).board.val.length ∧
      Mana.availableAt (InteractionActivation.seat g).board.val i = true := by
    intro i member; simpa using List.mem_singleton.mp member ▸ And.intro bound eligible
  have covers : Covers (Deployment.tapped (InteractionActivation.seat g).board.val [n.val])
      (InteractionActivation.seat g).board.val := by
    constructor
    · exact tapped_board _ _ selected
    · rw [ManaGame.ready_tapped _ _ (by simp) selected]
      exact Nat.sub_le _ _
  have colors := ManaColorOrder.spent_one (a := (InteractionActivation.seat g).board.val)
    ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩ lookup
  rw [frame]
  refine {
    actor := rfl,active := rfl,turn := rfl,phase := rfl,rng := rfl,nextId := rfl,
    land := rfl,combat := rfl,kept := rfl,declarations := rfl,mulligans := rfl,
    bottom := rfl,outcome := rfl,first_step := rfl,early := rfl,priority_point := rfl,
    priority := by rw [← fresh],mana := rfl,stack := rfl,
    life := ?_,hand := ?_,library := ?_,graveyard := ?_,boards := ?_,colors := ?_}
  all_goals
    intro player
    cases actor : g.actor <;> cases player <;>
      simp_all [TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,InteractionActivation.seat,
        Deployment.tapSeat,TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,
        Array.set_val_eq,Covers,ManaColorOrder.Covers]

end ManaWasteBoundary
