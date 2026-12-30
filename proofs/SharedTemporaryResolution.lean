import SharedTemporaryProgram
import SharedAbilityPost
import SharedOrdinaryPost

open Aeneas Aeneas.Std mtg_engine
namespace SharedTemporaryResolution
open SpellResource SpellResourcePost

theorem finish (g : Game) (controller : Player) (failed : Bool) (budget : Budget g) :
    Budget (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨budget.nonnegative,budget.power,budget.toughness⟩

@[step] theorem ability (g : Game) (spell : StackSpell) (p : spells.Program)
    (source : U8) (payload : spell.ability = some (source,p))
    (safe : SharedTemporaryProgram.Safe p) (charge : SharedTemporaryProgram.charge p = 0)
    (domain : SharedAbilityPost.Composition g spell p)
    (fresh : InteractionIdentity.Fresh g) (budget : Budget g) :
    spells.Game.resolve_program g spell p ⦃ r => Budget r ⦄ := by
  apply WP.spec_mono (SharedAbilityPost.resolves g spell p source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have growth := SharedTemporaryProgram.executed g after spell p _ _ failed safe effects fresh budget.nonnegative
  rw [charge] at growth
  have afterBudget := ActivatedResourceResolution.growth g after growth budget
  have cleanup := SharedTemporaryPost.cleanup after pruned post afterBudget.nonnegative
  rw [state]
  exact finish pruned spell.controller failed (ActivatedResourceResolution.growth after pruned cleanup afterBudget)

@[step] theorem ordinary (g : Game) (spell : StackSpell) (p : spells.Program)
    (payload : spell.ability = none) (registered : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Spell p)
    (domain : SharedOrdinaryPost.Composition g spell p)
    (fresh : InteractionIdentity.Fresh g) (budget : Budget g) :
    spells.Game.resolve_program g spell p ⦃ r => Budget r ⦄ := by
  have shape := SharedTemporaryProgram.ordinary_catalog spell.card registered p definition
  apply WP.spec_mono (SharedOrdinaryPost.resolves g spell p payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have growth := SharedTemporaryProgram.executed g after spell p _ _ failed shape.1 effects fresh budget.nonnegative
  rw [shape.2] at growth
  have cleanup := SharedTemporaryPost.ordinary after pruned spell post growth.nonnegative
  have credit := SharedTemporaryPost.ordinary_credit after pruned spell post
  have bp := budget.power
  have bt := budget.toughness
  have gp := growth.power
  have gt := growth.toughness
  have gg := growth.grave
  have cp := cleanup.power
  have ct := cleanup.toughness
  have bounded : Budget pruned := ⟨cleanup.nonnegative,by omega,by omega⟩
  rw [state]
  exact finish pruned spell.controller failed bounded

#print axioms ability
#print axioms ordinary
end SharedTemporaryResolution
