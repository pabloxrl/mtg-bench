import InteractionEndCombatSpec
import AdvancedTransitionInvariant
import InteractionEndCombat

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResumeCombat
open AdvancedResolve AdvancedClock AdvancedCombatData

theorem domain {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage) :
    AdvancedAdvance.Domain (closed g) := by
  have clock := (AdvancedClock.abstract_clock g).mp h.clock
  have life : LifeValid (closed g) := by
    intro p
    have bound := clock.1 p
    change (seatAt g p).life.val ≤ ceiling g
    simpa [WindowValid,windowCeiling,point] using bound
  have d := AdvancedGameDomain.resolution h
  have basic : AdvancedAccumulate.Domain (closed g) := ⟨d.boards,d.unique,d.cards,d.powerBudget,d.ids,d.physical,d.counters⟩
  have resolve : AdvancedResolve.Domain (closed g) :=
    ⟨basic,d.toughnessBudget,d.graves,d.life,d.marked_bound,d.combat_bound,d.entries,
      d.attackers,d.blockers,d.powers,d.assignedPower⟩
  refine ⟨resolve,life,?_,?_,phase,clock.2,
    AdvancedGameDomain.capacity (g := g) h,?_,AdvancedGameDomain.lands_outside (g := g) h,
    AdvancedGameDomain.blockers_count (g := g) h,?_⟩
  · exact h.valid.2.2.2.2.1
  · exact h.valid.2.2.2.2.2.1
  · intro player p hp
    have bounds := (CombatSnapshot.domain h).effective_toughness player p hp
    omega
  · intro c member
    exact (CombatPending.assignment_bound h c member).2

theorem data {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase = .Damage) (actor : g.actor = g.active) (empty : g.stack.val = []) :
    Data decks (closed g) (closed g) := by
  refine ⟨?_,?_,?_,h.budget,SpellResourceAllocation.seats_eq _ _ h.resources rfl,le_rfl,?_,h.plain⟩
  · unfold Frame closed
    simp [phase,actor]
  · intro p
    simpa [closed,TwoDeck.abstract,seatAt,empty] using h.valid.1 (TwoDeck.player p)
  · intro p
    exact List.Sublist.refl _
  · intro player q member
    exact ⟨q,member,AdvancedPrunedEntries.DeclarationAttributes.refl q⟩

theorem pending_valid {decks g i} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actor : g.actor = g.active) (holder : g.priority.holder = g.active)
    (passed : g.priority.passed = false) (empty : g.stack.val = []) (live : g.outcome = none)
    (pending : AdvancedPending.Next (closed g) (some i)) :
    DeploymentInvariant.Inv decks (closed g) := by
  have seats : ∀ p, TwoDeck.seatValid (decks p) ((TwoDeck.abstract g).seats p) := by
    intro p
    simpa [TwoDeck.abstract,empty] using h.valid.1 p
  have frame : TwoDeck.abstract (closed g) = AdvancedBoundaryState.closedDamage
      (TwoDeck.abstract g) (TwoDeck.abstract g).seats (TwoDeck.abstract g).combat
      g.first_damage_step (g.early_participants.val.map UScalar.val) := by
    simp [closed,AdvancedBoundaryState.closedDamage,AdvancedBoundaryState.damage,
      TwoDeck.abstract,TwoDeck.phase,phase,actor,holder,passed,live]
  constructor
  · rw [frame]
    apply AdvancedBoundaryState.closed_valid h.valid (Or.inr (by simp [TwoDeck.abstract,TwoDeck.phase,phase]))
      (by simp [TwoDeck.abstract,empty]) _ _ _ _ seats
    · exact List.Sublist.refl _
    · exact h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [← frame]
      simpa only [closed,TwoDeck.abstract] using CombatState.entries h.valid
    · have witness := AdvancedPendingWitness.witness pending
        (fun p hp => by have card := (AdvancedGameDomain.resolution h).cards g.active p hp; omega)
      simpa only [frame,AdvancedBoundaryState.closedDamage,AdvancedBoundaryState.damage] using witness
    · simpa [TwoDeck.abstract,live] using h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · exact h.budget
  · simpa [TwoDeck.LifeClock,TwoDeck.lifeCeiling,TwoDeck.combatAllowance,
      TwoDeck.abstract,TwoDeck.priorityPoint,closed,point] using h.clock
  · exact SpellResourceAllocation.seats_eq _ _ h.resources rfl
  · exact h.triggers_empty
  · exact h.plain
  · exact h.legacy

theorem priority_valid {decks g result pruned} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actor : g.actor = g.active) (empty : g.stack.val = []) (live : g.outcome = none)
    (effect : AdvancedResolve.Effect (closed g) result) (alive : result.outcome = none)
    (frame : pruned = {nextStep result with combat := pruned.combat})
    (retained : pruned.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries (nextStep result) result.combat.val)
    (clock : TwoDeck.LifeClock (TwoDeck.abstract (InteractionCombatAdvance.opened pruned .AfterDamage)))
    (window : WindowValid (InteractionCombatAdvance.opened pruned .AfterDamage)) :
    DeploymentInvariant.Inv decks (InteractionCombatAdvance.opened pruned .AfterDamage) := by
  have hd := domain h phase point
  have bounded := InteractionCombatClock.bounded _ window (by
    change pruned.turn.val ≤ 83
    rw [frame]
    change result.turn.val ≤ 83
    rw [(effect_frames effect).1]
    exact hd.turn_max)
  have bound : ∀ p, (seatAt result p).life.val ≤ 40000 := by
    intro p
    have hb := bounded p
    rw [frame] at hb
    exact hb
  have afterData := AdvancedCombatData.effect (data h phase actor empty) hd.toResolve effect bound hd.effective_toughness hd.lands_outside
  have dat := AdvancedCombatData.pruned afterData ⟨frame,retained⟩
  have entries : pruned.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries pruned g.combat.val := by
    rw [retained,frame,AdvancedStepDomain.effect_combat effect]
    rfl
  have groups := AdvancedPrunedEntries.retained h dat.origins
    (by rw [dat.frame]; rfl) (by rw [dat.frame]) entries
  have halive : ∀ p, 0 < (seatAt pruned p).life.val := by
    have hf := AdvancedEffectFacts.alive effect (AdvancedStart.alive (g := g) h live) alive
    rw [frame]
    exact hf
  let seats := (TwoDeck.abstract pruned).seats
  let cs := (TwoDeck.abstract pruned).combat
  have hab : TwoDeck.abstract (InteractionCombatAdvance.opened pruned .AfterDamage) =
      AdvancedBoundaryState.priority (TwoDeck.abstract g) seats cs pruned.first_damage_step
        (pruned.early_participants.val.map UScalar.val) .afterDamage := by
    have outcome : pruned.outcome = none := by rw [frame]; exact alive
    rw [dat.frame]
    simp [AdvancedBoundaryState.priority,AdvancedBoundaryState.damage,InteractionCombatAdvance.opened,
      closed,seats,cs,TwoDeck.abstract,TwoDeck.phase,TwoDeck.priorityPoint,outcome]
  have triggers : pruned.triggers.pending.val = [] := by rw [dat.frame]; exact h.triggers_empty
  refine ⟨?_,dat.budget,clock,SpellResourceAllocation.seats_eq _ _ dat.resources rfl,triggers,dat.plain,h.legacy⟩
  rw [hab]
  apply AdvancedBoundaryState.priority_valid_empty h.valid
    (Or.inr (by simp [TwoDeck.abstract,TwoDeck.phase,phase])) (by simp [TwoDeck.abstract,empty])
    seats cs pruned.first_damage_step (pruned.early_participants.val.map UScalar.val) .afterDamage
  · intro p
    cases p
    · exact dat.seats .One
    · exact dat.seats .Two
  · simpa [TwoDeck.boardIds,AdvancedBoundaryState.priority,AdvancedBoundaryState.damage,seats,
      TwoDeck.abstract,TwoDeck.seat,TwoDeck.permanent,List.map_map,Function.comp_def,seatAt,TwoDeck.player,closed]
      using (dat.ids .One).append (dat.ids .Two)
  · exact groups.2.1
  · exact groups.2.2
  · rw [← hab]
    exact groups.1
  · intro p
    cases p
    · exact halive .One
    · exact halive .Two

theorem terminal_valid {decks g result} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actor : g.actor = g.active) (holder : g.priority.holder = g.active)
    (empty : g.stack.val = []) (live : g.outcome = none)
    (effect : AdvancedResolve.Effect (closed g) result)
    (clock : TwoDeck.LifeClock (TwoDeck.abstract (InteractionCombatAdvance.finished result)))
    (window : WindowValid (InteractionCombatAdvance.finished result)) :
    DeploymentInvariant.Inv decks (InteractionCombatAdvance.finished result) := by
  have hd := domain h phase point
  have bounded := InteractionCombatClock.bounded _ window (by
    change result.turn.val ≤ 83
    rw [(effect_frames effect).1]
    exact hd.turn_max)
  have bound : ∀ p, (seatAt result p).life.val ≤ 40000 := bounded
  have dat := AdvancedCombatData.effect (data h phase actor empty) hd.toResolve effect bound hd.effective_toughness hd.lands_outside
  let seats := (TwoDeck.abstract result).seats
  have hs : ∀ p, TwoDeck.seatValid (decks p) (seats p) := by
    intro p
    cases p
    · exact dat.seats .One
    · exact dat.seats .Two
  have hout := AdvancedEffectFacts.outcome effect
  have hother : TwoDeck.player (Foundation.other g.active) = TwoDeck.other (TwoDeck.player g.active) := by
    cases g.active <;> rfl
  have hab : TwoDeck.abstract (InteractionCombatAdvance.finished result) =
      CombatState.finish (TwoDeck.abstract g) seats := by
    rw [dat.frame]
    simp [InteractionCombatAdvance.finished,seats,CombatState.finish,TwoDeck.abstract,TwoDeck.phase,
      TwoDeck.loss,hout,seatAt,hother,TwoDeck.seat,closed,live]
  have triggers : result.triggers.pending.val = [] := by rw [dat.frame]; exact h.triggers_empty
  refine ⟨?_,dat.budget,clock,SpellResourceAllocation.seats_eq _ _ dat.resources rfl,triggers,dat.plain,h.legacy⟩
  rw [hab]
  apply CombatState.finish_valid_empty h.valid
    (Or.inr (by simp [TwoDeck.abstract,TwoDeck.phase,phase]))
    (by simp [TwoDeck.abstract,empty]) (by simp [TwoDeck.abstract,holder])
    (by simp [TwoDeck.abstract,live]) seats hs
  · simpa [TwoDeck.boardIds,CombatState.finish,seats,TwoDeck.abstract,TwoDeck.seat,
      TwoDeck.permanent,List.map_map,Function.comp_def,seatAt,TwoDeck.player,closed]
      using (dat.ids .One).append (dat.ids .Two)
  · exact dat.active_life

/-- Resuming after first-strike priority handles allocation, automatic normal
    damage, and a terminal outcome, with every branch proved from the open state. -/
@[step] theorem advance {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actor : g.actor = g.active) (holder : g.priority.holder = g.active)
    (passed : g.priority.passed = false) (normal : g.first_damage_step = false)
    (empty : g.stack.val = []) (live : g.outcome = none) :
    Game.advance_damage (closed g) ⦃ r => DeploymentInvariant.Inv decks r ∧
      AdvancedAdvance.Transition (closed g) r ⦄ := by
  have hd := domain h phase point
  apply WP.spec_mono (AdvancedAdvance.advance (closed g) hd)
  intro r hr
  obtain ⟨transition,window⟩ := hr
  have clock := AdvancedBoundary.clock transition window hd.snapshot
  refine ⟨?_,transition⟩
  cases transition with
  | pending i pending => exact pending_valid h phase point actor holder passed empty live pending
  | terminal result hn effect over => exact terminal_valid h phase point actor holder empty live effect clock window
  | normal result pruned hn effect alive normal frame retained =>
    exact priority_valid h phase point actor empty live effect alive frame retained clock window
  | early result pruned hn effect alive first frame retained =>
    have same := (effect_frames effect).2.2.1
    have nofirst : result.first_damage_step = false := same.trans normal
    simp [nofirst] at first

end InteractionResumeCombat
