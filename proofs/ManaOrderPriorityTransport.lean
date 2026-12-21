import ManaOrderSpellResolution

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderPriorityTransport
open ManaObservation ManaOrder ManaOrderCleanup

theorem zero_same {a b : interaction.ManaPool}
    (ha : InteractionMana.amounts a = List.replicate 6 0)
    (hb : InteractionMana.amounts b = List.replicate 6 0) : a = b :=
  InteractionPaymentComplete.amounts_injective a b (ha.trans hb.symm)

theorem reset {g h} (e : State g h) (pool : interaction.ManaPool) :
    State (InteractionResumeInvariant.reset g pool) (InteractionResumeInvariant.reset h pool) :=
  {e with
    actor := e.active, mana := rfl,
    priority := by simp only [InteractionResumeInvariant.reset,e.active]}

theorem entered {g h a b} (e : State g h)
    (ha : InteractionPassEffect.Entered g a) (hb : InteractionPassEffect.Entered h b) : State a b := by
  obtain ⟨pool,zero,rfl⟩ := ha
  obtain ⟨pool',zero',rfl⟩ := hb
  have same := zero_same zero zero'
  subst pool'
  exact {reset e pool with phase := rfl, priority_point := rfl}

theorem upkeep {g h a b} (e : State g h)
    (ha : InteractionUpkeep.Effect g a) (hb : InteractionUpkeep.Effect h b) : State a b := by
  obtain ⟨pool,zero,ha⟩ := ha
  obtain ⟨pool',zero',hb⟩ := hb
  have same := zero_same zero zero'
  subst pool'
  have old : Seats (InteractionDraw.activeSeat g) (InteractionDraw.activeSeat h) := by
    change Seats (TurnCleanup.seatAt g g.active) (TurnCleanup.seatAt h h.active)
    rw [← e.active]
    exact seats e g.active
  rcases ha with ⟨empty,rfl⟩ | ⟨lib,hand,c,cards,handCards,rfl⟩ <;>
    rcases hb with ⟨empty',rfl⟩ | ⟨lib',hand',c',cards',handCards',rfl⟩
  · exact {reset e pool with
      phase := rfl,priority_point := rfl,
      outcome := by simp only [InteractionUpkeep.failed,e.active]}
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
    have base := reset e pool
    have replaced := ManaOrderSpellTransport.replaced base g.active
      (show Seats {InteractionDraw.activeSeat g with library := lib,hand}
        {InteractionDraw.activeSeat h with library := lib,hand} from
        {old with library := rfl,hand := rfl})
    have changed : State
        {InteractionResumeInvariant.reset g pool with
          seats := g.seats.set
            (OpeningTransition.actorIndex g.active) {InteractionDraw.activeSeat g with library := lib,hand}}
        {InteractionResumeInvariant.reset h pool with
          seats := h.seats.set
            (OpeningTransition.actorIndex h.active) {InteractionDraw.activeSeat h with library := lib,hand}} := by
      simpa only [InteractionResumeInvariant.reset,← e.active] using replaced
    exact {changed with phase := rfl,priority_point := rfl}

theorem blockers {g h a b} (e : State g h)
    (ha : InteractionPassEffect.Blockers g a) (hb : InteractionPassEffect.Blockers h b) : State a b := by
  obtain ⟨pool,initial,zero,snapshot,frame,transition⟩ := ha
  obtain ⟨pool',initial',zero',snapshot',frame',transition'⟩ := hb
  have same := zero_same zero zero'
  subst pool'
  have early : initial.early_participants = initial'.early_participants := by
    apply alloc.vec.Vec.ext
    rw [snapshot,snapshot',ManaOrderCombatState.combat_early e,e.combat]
  apply ManaOrderDecisions.advance _ transition transition'
  rw [frame,frame']
  exact {reset e pool with
    actor := e.active,phase := rfl,priority_point := rfl,early := early,
    first_step := by rw [early]}

theorem resumed {g h a b} (e : State g h)
    (ha : InteractionPassEffect.Resumed g a) (hb : InteractionPassEffect.Resumed h b) : State a b := by
  obtain ⟨pool,zero,transition⟩ := ha
  obtain ⟨pool',zero',transition'⟩ := hb
  have same := zero_same zero zero'
  subst pool'
  apply ManaOrderDecisions.advance _ transition transition'
  exact {reset e pool with priority_point := rfl}

theorem boundary {g h a b} (e : State g h)
    (ha : InteractionPassEffect.Boundary g a) (hb : InteractionPassEffect.Boundary h b) : State a b := by
  simp only [InteractionPassEffect.Boundary,← e.priority_point,← e.phase,← e.turn] at ha hb
  cases point : g.priority_point with
  | none =>
    simp only [point] at ha hb
    by_cases main : g.phase = .Main1
    · simp only [main,↓reduceIte] at ha hb
      obtain ⟨pool,zero,rfl⟩ := ha
      obtain ⟨pool',zero',rfl⟩ := hb
      have same := zero_same zero zero'
      subst pool'
      exact {reset e pool with phase := rfl,priority_point := rfl}
    · simp only [main,↓reduceIte] at ha hb
      obtain ⟨pool,zero,rfl⟩ := ha
      obtain ⟨pool',zero',rfl⟩ := hb
      have same := zero_same zero zero'
      subst pool'
      exact {reset e pool with priority_point := rfl}
  | some p =>
    cases p <;> simp only [point] at ha hb
    case Upkeep =>
      by_cases first : g.turn = 1#u16 <;> simp only [first,↓reduceIte] at ha hb
      · exact entered e ha hb
      · exact upkeep e ha hb
    case Draw => exact entered e ha hb
    case BeginningCombat =>
      obtain ⟨pool,zero,rfl⟩ := ha
      obtain ⟨pool',zero',rfl⟩ := hb
      have same := zero_same zero zero'
      subst pool'
      exact {reset e pool with phase := rfl,priority_point := rfl}
    case AfterAttackers =>
      obtain ⟨pool,zero,ha⟩ := ha
      obtain ⟨pool',zero',hb⟩ := hb
      have same := zero_same zero zero'
      subst pool'
      rcases ha with ⟨empty,rfl⟩ | ⟨nonempty,rfl⟩ <;>
        rcases hb with ⟨empty',rfl⟩ | ⟨nonempty',rfl⟩
      · exact {reset e pool with priority_point := rfl}
      · exact False.elim (nonempty' (by rw [← e.combat]; exact empty))
      · exact False.elim (nonempty (by rw [e.combat]; exact empty'))
      · exact {reset e pool with
          actor := congrArg Foundation.other e.active,phase := rfl,priority_point := rfl}
    case AfterBlockers => exact blockers e ha hb
    case AfterFirstDamage => exact resumed e ha hb
    case AfterDamage =>
      obtain ⟨pool,zero,rfl⟩ := ha
      obtain ⟨pool',zero',rfl⟩ := hb
      have same := zero_same zero zero'
      subst pool'
      exact {reset e pool with priority_point := rfl}
    case EndCombat =>
      obtain ⟨pool,zero,rfl⟩ := ha
      obtain ⟨pool',zero',rfl⟩ := hb
      have same := zero_same zero zero'
      subst pool'
      exact {reset e pool with
        phase := rfl,priority_point := rfl,combat := rfl,early := rfl,first_step := rfl}
    case EndStep =>
      obtain ⟨pool,zero,cleanup⟩ := ha
      obtain ⟨pool',zero',cleanup'⟩ := hb
      have same := zero_same zero zero'
      subst pool'
      apply ManaOrderCleanup.cleanup _ cleanup cleanup'
      exact {reset e pool with phase := rfl,priority_point := rfl}

end ManaOrderPriorityTransport

namespace ManaOrderBoundary
open ManaOrder
/-- Actual Pass transport covers first-pass ownership, a single stack resolution,
and every empty-stack boundary including draw, cleanup and combat windows. -/
theorem pass {decks decks' g h a b} (e : State g h)
    (domain : DeploymentInvariant.Inv decks g) (domain' : DeploymentInvariant.Inv decks' h)
    (ha : Composition.Effect g .Pass a) (hb : Composition.Effect h .Pass b) : State a b := by
  change InteractionPassEffect.Effect g a at ha
  change InteractionPassEffect.Effect h b at hb
  have passedSame := congrArg interaction.PriorityWindow.passed e.priority
  have stackSame := congrArg alloc.vec.Vec.val e.stack
  simp only [InteractionPassEffect.Effect,← passedSame,← stackSame] at ha hb
  cases passed : g.priority.passed <;> simp only [passed,Bool.false_eq_true,↓reduceIte] at ha hb
  · rw [ha,hb]
    exact {e with
      actor := congrArg InteractionPriority.other e.actor,
      priority := by simp only [e.priority,e.actor]}
  · by_cases empty : g.stack.val = [] <;> simp only [empty,↓reduceIte] at ha hb
    · exact ManaOrderPriorityTransport.boundary e ha hb
    · exact ManaOrderSpellResolution.resolved e domain domain' ha hb
end ManaOrderBoundary
