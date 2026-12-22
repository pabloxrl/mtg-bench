import ManaOrderSpellResolution

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderPriorityTransport
open ManaObservation ManaOrder ManaOrderCleanup

theorem zero_same {a b : interaction.ManaPool}
    (ha : InteractionMana.amounts a = List.replicate 6 0)
    (hb : InteractionMana.amounts b = List.replicate 6 0) : a = b :=
  InteractionPaymentComplete.amounts_injective a b (ha.trans hb.symm)

theorem draw {g h a b} (e : State g h)
    (ha : TurnDraw.Effect g a) (hb : TurnDraw.Effect h b) : State a b := by
  have old : Seats (InteractionDraw.activeSeat g) (InteractionDraw.activeSeat h) := by
    change Seats (TurnCleanup.seatAt g g.active) (TurnCleanup.seatAt h h.active)
    rw [← e.active]
    exact seats e g.active
  rcases ha with ⟨empty,rfl⟩ | ⟨lib,hand,c,cards,handCards,rfl⟩ <;>
    rcases hb with ⟨empty',rfl⟩ | ⟨lib',hand',c',cards',handCards',rfl⟩
  · exact {e with
      phase := rfl,
      outcome := by simp only [TurnDraw.Effect,e.active]}
  · have impossible := cards'
    rw [← old.library,empty] at impossible
    simp at impossible
  · have impossible := cards
    rw [old.library,empty'] at impossible
    simp at impossible
  · have eqCards := cards.trans ((congrArg alloc.vec.Vec.val old.library).trans cards'.symm)
    have lastSame : c = c' := by simpa using List.append_inj_right' eqCards (by simp)
    subst c'
    have libSame : lib = lib' := by
      apply alloc.vec.Vec.ext
      exact List.append_cancel_right eqCards
    have handSame : hand = hand' := by
      apply alloc.vec.Vec.ext
      rw [handCards,handCards',old.hand]
    subst lib' hand'
    have base := e
    have replaced := ManaOrderSpellTransport.replaced base g.active
      (show Seats {InteractionDraw.activeSeat g with library := lib,hand}
        {InteractionDraw.activeSeat h with library := lib,hand} from
        {old with library := rfl,hand := rfl})
    have changed : State
        {g with
          seats := g.seats.set
            (OpeningTransition.actorIndex g.active) {InteractionDraw.activeSeat g with library := lib,hand}}
        {h with
          seats := h.seats.set
            (OpeningTransition.actorIndex h.active) {InteractionDraw.activeSeat h with library := lib,hand}} := by
      simpa only [← e.active] using replaced
    exact {changed with phase := rfl}

theorem opened {g h} (e : State g h) (point : PriorityPoint) :
    State (ActivatedBoundaryEffect.opened g point) (ActivatedBoundaryEffect.opened h point) :=
  {e with
    actor := e.active,priority_point := rfl,
    priority := by simp only [ActivatedBoundaryEffect.opened,e.active]}

theorem raw_boundary {g h a b} (e : State g h)
    (ha : ActivatedBoundaryEffect.Effect g a) (hb : ActivatedBoundaryEffect.Effect h b) : State a b := by
  cases point : g.priority_point with
  | none =>
    have other := e.priority_point.symm.trans point
    simp only [ActivatedBoundaryEffect.Effect,point,other] at ha hb
    by_cases cond : g.phase = .Main1
    · rw [if_pos cond] at ha
      rw [if_pos (e.phase.symm.trans cond)] at hb
      rw [ha,hb]
      have phased : State {g with phase := .Attack} {h with phase := .Attack} := {e with phase := rfl}
      exact opened phased _
    · rw [if_neg cond] at ha
      rw [if_neg (by simpa only [← e.phase] using cond)] at hb
      rw [ha,hb]; exact opened e _
  | some p =>
    have other := e.priority_point.symm.trans point
    cases p <;> simp only [ActivatedBoundaryEffect.Effect,point,other] at ha hb
    case Upkeep =>
      by_cases first : g.turn = 1#u16
      · rw [if_pos first] at ha
        rw [if_pos (e.turn.symm.trans first)] at hb
        rw [ha,hb]; exact {e with phase := rfl,priority_point := rfl}
      · rw [if_neg first] at ha
        rw [if_neg (by simpa only [← e.turn] using first)] at hb
        obtain ⟨drawn,hd,rfl⟩ := ha
        obtain ⟨drawn',hd',rfl⟩ := hb
        have base : State {g with priority_point := none} {h with priority_point := none} := {e with priority_point := rfl}
        have related := draw base hd hd'
        rw [related.outcome]
        split <;> first | exact opened related _ | exact related
    case Draw => rw [ha,hb]; exact {e with phase := rfl,priority_point := rfl}
    case BeginningCombat => rw [ha,hb]; exact {e with phase := rfl,priority_point := rfl}
    case AfterAttackers =>
      by_cases empty : g.combat.val = []
      · rw [if_pos empty] at ha
        rw [if_pos (by simpa only [← e.combat] using empty)] at hb
        rw [ha,hb]; exact opened e _
      · rw [if_neg empty] at ha
        rw [if_neg (by simpa only [← e.combat] using empty)] at hb
        rw [ha,hb]; exact {e with actor := congrArg Foundation.other e.active,phase := rfl,priority_point := rfl}
    case AfterBlockers =>
      obtain ⟨initial,snapshot,frame,transition⟩ := ha
      obtain ⟨initial',snapshot',frame',transition'⟩ := hb
      have entering : State (ActivatedDamageEntry.entering g) (ActivatedDamageEntry.entering h) :=
        {e with phase := rfl,priority_point := rfl}
      have early : initial.early_participants = initial'.early_participants := by
        apply alloc.vec.Vec.ext
        rw [snapshot,snapshot',ManaOrderCombatState.combat_early entering,e.combat]
      apply ManaOrderDecisions.advance _ transition transition'
      rw [frame,frame']
      exact {entering with early := early,first_step := by rw [early]}
    case AfterFirstDamage =>
      have base : State {g with priority_point := none} {h with priority_point := none} := {e with priority_point := rfl}
      exact ManaOrderDecisions.advance base ha hb
    case AfterDamage => rw [ha,hb]; exact opened e _
    case EndCombat =>
      rw [ha,hb]
      exact {e with actor := e.active,phase := rfl,priority_point := rfl,combat := rfl,first_step := rfl,early := rfl}
    case EndStep =>
      have base : State {g with phase := .Cleanup,priority_point := none} {h with phase := .Cleanup,priority_point := none} :=
        {e with phase := rfl,priority_point := rfl}
      exact ManaOrderCleanup.cleanup base ha hb

theorem boundary {g h a b} (e : State g h)
    (ha : ActivatedPassEffect.Boundary g a) (hb : ActivatedPassEffect.Boundary h b) : State a b := by
  obtain ⟨pool,zero,left⟩ := ha
  obtain ⟨pool',zero',right⟩ := hb
  have equal := zero_same zero zero'
  subst pool'
  apply raw_boundary _ left right
  exact {e with
    actor := e.active,mana := rfl,
    priority := by simp only [ActivatedWindowFrames.cleared,e.priority]}

end ManaOrderPriorityTransport

namespace ManaOrderBoundary
open ManaOrder
/-- Actual Pass transport covers waiting, mixed stack resolution and every boundary. -/
theorem pass {decks decks' g h a b} (e : State g h)
    (domain : ActivatedInvariant.Domain decks g) (domain' : ActivatedInvariant.Domain decks' h)
    (ha : Composition.Effect g .Pass a) (hb : Composition.Effect h .Pass b) : State a b := by
  change ActivatedPassEffect.Effect g a at ha
  change ActivatedPassEffect.Effect h b at hb
  have passedSame := congrArg interaction.PriorityWindow.passed e.priority
  have stackSame := congrArg alloc.vec.Vec.val e.stack
  simp only [ActivatedPassEffect.Effect,← passedSame,← stackSame] at ha hb
  cases passed : g.priority.passed <;> simp only [passed,Bool.false_eq_true,↓reduceIte] at ha hb
  · rw [ha,hb]
    exact {e with
      actor := congrArg InteractionPriority.other e.actor,
      priority := by simp only [e.priority,e.actor]}
  · by_cases empty : g.stack.val = [] <;> simp only [empty,↓reduceIte] at ha hb
    · exact ManaOrderPriorityTransport.boundary e ha hb
    · exact ManaOrderSpellResolution.resolved e domain domain' ha hb
end ManaOrderBoundary
