import AdvancedGameDomain
import AdvancedBoundary

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedFinish
open CombatInvariant CombatAPI AdvancedGameDomain

/-- The real FinishBlocks API action initializes the early-participant snapshot
    and executes the checked one- or two-step transition. -/
@[step] theorem finish_blocks {decks g} (h : Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧
      ∃ initial, initial.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly g) ∧
        initial = {prepare g with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty} ∧
        AdvancedAdvance.Transition initial r.2 ∧
        TwoDeck.LifeClock (TwoDeck.abstract r.2) ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with CombatAPI.block_domain_menu g (CombatInvariant.block_domain h hp ho) as ⟨actions,ha⟩
  rw [OpeningActions.contains_refines]
  have hm : Action.FinishBlocks ∈ actions.val := by simp [ha, CombatAPI.blockMenu]
  simp only [alloc.vec.Vec.deref, Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok]
  rw [Foundation.player_index_refines]
  simp only [bind_ok]
  rw [← ho]
  step with begin_checked h hp as ⟨initial,hearly,hframe,hd⟩
  step with AdvancedAdvance.advance initial hd as ⟨after,ht,hl⟩
  exact ⟨initial,hearly,hframe,ht,AdvancedBoundary.clock ht hl hd.snapshot⟩

end AdvancedFinish
