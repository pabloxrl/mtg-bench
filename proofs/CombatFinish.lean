import CombatResolution
import AdvancedFinish

open Aeneas Aeneas.Std mtg_engine
namespace CombatFinish

/-- One required damage step may lead to another step, or to a new allocation
    choice after state-based removal. -/
abbrev Advance := AdvancedAdvance.Transition

/-- Starting combat initializes the eligibility snapshot before advancing. -/
def Started (g r : Game) : Prop := ∃ initial,
  initial.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly g) ∧
  initial = {AdvancedGameDomain.prepare g with
    early_participants := initial.early_participants
    first_damage_step := !initial.early_participants.val.isEmpty} ∧
  Advance initial r

@[step] theorem advance (g : Game) (h : AdvancedAdvance.Domain g) :
    Game.advance_damage g ⦃ r => Advance g r ∧ AdvancedClock.LifeValid r ⦄ :=
  AdvancedAdvance.advance g h

@[step] theorem finish_blocks {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Started g r.2 ⦄ := by
  apply WP.spec_mono (AdvancedFinish.finish_blocks h hp ho)
  rintro ⟨result,r⟩ ⟨hok,initial,hs,hf,he,_⟩
  exact ⟨hok,initial,hs,hf,he⟩

end CombatFinish
