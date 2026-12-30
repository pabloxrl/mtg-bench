import SharedDamageResolution
import SharedDamageBudget

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamagePost

/-- The compact damage family shares the same ordinary cleanup as typed
programs. Arithmetic for both targets is reserved before the first instruction. -/
structure Composition (g : Game) (spell : StackSpell) (first second : U16) : Prop where
  damage : SharedDamageBudget.Ready g (first.val + second.val)
  post : ∀ after, SharedDamageBudget.Effects g spell.targets first second after →
    SharedOrdinaryPost.Ready after spell

@[step] theorem resolves (g : Game) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none) (registered : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Damage first second)
    (domain : Composition g spell first second) :
    Game.resolve_spell g spell ⦃ r => ∃ after pruned,
      SharedDamageBudget.Effects g spell.targets first second after ∧
      SharedOrdinaryPost.Post after spell pruned ∧ r = InteractionDamageResolution.finish pruned ⦄ := by
  obtain ⟨after,effects,meaning,remaining⟩ := InteractionEffects.exact_result _ _
    (SharedDamageBudget.effects g spell.targets first second domain.damage)
  have ready := domain.post after meaning
  have big : 40 ≤ Usize.max := by scalar_tac
  have space := lt_of_lt_of_le ready.room big
  obtain ⟨grave,pushed,added⟩ := InteractionEffects.exact_result _ _
    (alloc.vec.Vec.push_spec (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard spell.card space)
  obtain ⟨cleared,pruned,removal,pruning,post⟩ := SharedCleanup.cleanup
    {after with seats := SpellPost.seated after spell grave}
    (SharedOrdinaryPost.seated_ready after spell ready grave added)
  step with SharedDamageResolution.resolves g after spell first second ordinary registered definition effects
    space grave added cleared pruned ⟨removal,pruning⟩ as ⟨r,result⟩
  exact ⟨after,pruned,meaning,⟨grave,added,post⟩,result⟩

#print axioms resolves
end SharedDamagePost
