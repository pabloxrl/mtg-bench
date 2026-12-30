import AdvancedGameDomain
import AdvancedBoundary
import AdvancedCombatData
import TriggerLegacyCombat
import TriggerMenu

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedFinish
open OpeningTransition OpeningActions InteractionCombatAdvance

/-- Finishing declarations opens active-player priority. Damage initialization
    belongs to the later empty-stack second pass, not this declaration action. -/
@[step] theorem finish_blocks (g : Game) (actions : alloc.vec.Vec Action)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : Action.FinishBlocks ∈ actions.val) :
    Game.apply g g.actor .FinishBlocks ⦃ r =>
      r.1 = .Ok () ∧ r.2 = opened g .AfterBlockers ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions _ live menu member (by simp [TriggerMenu.PlacementChoice])
  unfold Game.apply
  simp only [live, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, menu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp [Slice.from_val, member, player_index_exact, Game.open_priority,
    interaction.PriorityWindow.new, opened, live, TriggerPlacement.empty_actor_eq _ empty]

@[step] theorem finish_attacks (g : Game) (actions : alloc.vec.Vec Action)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : Action.FinishAttacks ∈ actions.val) :
    Game.apply g g.actor .FinishAttacks ⦃ r =>
      r.1 = .Ok () ∧ r.2 = opened g .AfterAttackers ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions _ live menu member (by simp [TriggerMenu.PlacementChoice])
  unfold Game.apply
  simp only [live, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, menu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp [Slice.from_val, member, player_index_exact, Game.open_priority,
    interaction.PriorityWindow.new, opened, live, TriggerPlacement.empty_actor_eq _ empty]

/-- Closing the blocker-response window initializes the early snapshot and
    performs one checked damage step. The prepared protocol matches the state
    restored by an empty-stack second pass. -/
@[step] theorem after_blockers {decks g} (h : CombatInvariant.Inv decks g)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active, g.active, false⟩) :
    Game.advance_priority_window (opened g .AfterBlockers) ⦃ r =>
      ∃ initial, initial.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly g) ∧
        initial = {AdvancedGameDomain.prepare g with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty} ∧
        AdvancedAdvance.Transition initial r ∧ InteractionCombatClock.Valid r ⦄ := by
  have prepared : {opened g .AfterBlockers with phase := .Damage, priority_point := none} =
      AdvancedGameDomain.prepare g := by
    simp [opened, AdvancedGameDomain.prepare, ← point, ← protocol]
  simp only [Game.advance_priority_window, opened]
  change (do
    let initial ← Game.begin_damage {opened g .AfterBlockers with phase := .Damage, priority_point := none}
    Game.advance_damage initial) ⦃ r => _ ⦄
  rw [prepared]
  step with AdvancedGameDomain.begin_checked h phase point as ⟨initial, snapshot, frame, domain⟩
  step with AdvancedAdvance.advance initial domain as ⟨after, transition, clock⟩
  exact ⟨initial, snapshot, frame, transition, clock⟩

def waiting (g : Game) : Game :=
  {opened g .AfterBlockers with actor := InteractionPriority.other g.active, priority := ⟨g.active, InteractionPriority.other g.active, true⟩}

def AfterPools (g r : Game) : Prop :=
      ∃ pool initial, InteractionMana.amounts pool = List.replicate 6 0 ∧
        initial.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly g) ∧
        initial = {AdvancedGameDomain.prepare {g with mana := Array.repeat 2#usize pool} with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty} ∧
        AdvancedAdvance.Transition initial r ∧ InteractionCombatClock.Valid r

@[step] theorem after_blockers_pass {decks g} (h : CombatInvariant.Inv decks g)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active, g.active, false⟩)
    (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions (waiting g) = .ok actions)
    (member : Action.Pass ∈ actions.val) :
    Game.apply (waiting g) (waiting g).actor .Pass ⦃ r => r.1 = .Ok () ∧
      AfterPools g r.2 ⦄ := by
  have empty : g.stack.length = 0 := by
    change g.stack.val.length = 0
    rw [AdvancedCombatData.empty_stack h (Or.inl phase) point]
    rfl
  apply InteractionPass.advances (waiting g) actions (AfterPools g) live menu member rfl rfl empty ?_
    (by
      rintro r ⟨pool,initial,zero,snapshot,frame,transition,clock⟩
      rw [TriggerLegacyCombat.transition transition,frame]
      exact h.triggers_empty)
  intro pool zero
  have base : CombatInvariant.Inv decks {g with mana := Array.repeat 2#usize pool} :=
    ⟨h.valid, h.budget, h.clock, SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩
  apply WP.spec_mono (after_blockers base phase point protocol)
  intro r hr
  obtain ⟨initial, snapshot, frame, transition, clock⟩ := hr
  exact ⟨pool, initial, zero, snapshot, frame, transition, clock⟩

end AdvancedFinish
