import AdvancedTransitionInvariant
import AdvancedFinish

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedFinishInvariant
open AdvancedResolve AdvancedClock AdvancedCombatData AdvancedAdvance

theorem transition_valid {decks g initial after} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none)
    (hi : initial = {AdvancedGameDomain.prepare g with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty})
    (ht : Transition initial after) (hl : WindowValid after) : CombatInvariant.Inv decks after := by
  have hd := AdvancedGameDomain.started_domain h hp point hi
  have hdata := initialized h (empty_stack h (Or.inl hp) point) hi
  have hnone : initial.outcome = none := by rw [hi]; exact ho
  have basis : AdvancedAllocationDomain.Basis g initial := by intro post; rw [hi]
  have halive : ∀ p, 0 < (seatAt initial p).life.val := by rw [hi]; exact AdvancedStart.alive (g := g) h ho
  have groups := AdvancedStart.groups h hi
  exact AdvancedTransitionInvariant.preserved h (Or.inl hp) point holder ho hd hdata basis hnone halive
    groups.1 groups.2.1 groups.2.2 ht hl

/-- Finishing blocker declarations preserves the invariant by opening priority;
    it performs no damage resolution. -/
@[step] theorem finish_blocks_valid {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ CombatInvariant.Inv decks r.2 ⦄ :=
  CombatInvariant.finish_block_declarations_valid h hp point ho

/-- The later legal second pass empties pools and begins damage. Every actual
    pending, terminal and response-window result preserves the invariant. -/
@[step] theorem after_blockers_pass_valid {decks g} (h : CombatInvariant.Inv decks g)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active, g.active, false⟩)
    (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions (AdvancedFinish.waiting g) = .ok actions)
    (member : Action.Pass ∈ actions.val) :
    Game.apply (AdvancedFinish.waiting g) (AdvancedFinish.waiting g).actor .Pass ⦃ r =>
      r.1 = .Ok () ∧ CombatInvariant.Inv decks r.2 ∧ AdvancedFinish.AfterPools g r.2 ⦄ := by
  apply WP.spec_mono (AdvancedFinish.after_blockers_pass h phase point protocol live actions menu member)
  rintro ⟨result,r⟩ ⟨ok,effect⟩
  obtain ⟨pool,initial,zero,snapshot,frame,transition,clock⟩ := effect
  have base : CombatInvariant.Inv decks {g with mana := Array.repeat 2#usize pool} :=
    ⟨h.valid,h.budget,h.clock,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩
  refine ⟨ok,?_,pool,initial,zero,snapshot,frame,transition,clock⟩
  exact transition_valid base phase point (by simp [protocol]) live frame transition clock

end AdvancedFinishInvariant
