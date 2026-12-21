import InteractionDamageBoard
import AdvancedPrunedEntries

open Aeneas Aeneas.Std mtg_engine
namespace InteractionDamageCombat
open InteractionResolutionState

theorem same {before after : Permanent}
    (shape : InteractionEffectFrames.shape before = InteractionEffectFrames.shape after) :
    AdvancedEffectFacts.SameAttributes before after := by
  have id := congrArg TwoDeck.Permanent.id shape
  have card := congrArg TwoDeck.Permanent.card shape
  have tapped := congrArg TwoDeck.Permanent.tapped shape
  have sick := congrArg TwoDeck.Permanent.sick shape
  simp only [InteractionEffectFrames.shape,TwoDeck.permanent] at id card
  have power := congrArg TwoDeck.Permanent.temporaryPower shape
  have toughness := congrArg TwoDeck.Permanent.temporaryToughness shape
  have grants := congrArg TwoDeck.Permanent.temporaryGrants shape
  refine ⟨?_,?_,tapped,sick,power,toughness,grants⟩ <;> scalar_tac

theorem frame {g rest spell targets first second after pruned}
    (effect : InteractionEffects.Effects (InteractionStack.popped g rest) targets first second after)
    (post : Post after spell pruned) :
    pruned = {InteractionStack.popped g rest with seats := pruned.seats,combat := pruned.combat} := by
  rw [(InteractionResolutionFrames.post post).1,(InteractionEffectFrames.effects effect).1.1]

theorem combat {g rest spell targets first second after pruned}
    (effect : InteractionEffects.Effects (InteractionStack.popped g rest) targets first second after)
    (post : Post after spell pruned) :
    pruned.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries pruned g.combat.val := by
  obtain ⟨grave,r0,r1,hgrave,h0,h1,frame,combat⟩ := post
  have aftercombat : after.combat = g.combat := by rw [(InteractionEffectFrames.effects effect).1.1]; rfl
  rw [frame]
  unfold AdvancedSurvivors.entries AdvancedSurvivors.entry AdvancedSurvivors.Blockers
    AdvancedSurvivors.live AdvancedSurvivors.board at combat ⊢
  simpa only [aftercombat] using combat

/-- Pruning after a stack spell preserves attacker/blocker identity, declaration
    constraints and historical blocking in every live priority phase. -/
theorem entries {decks g rest spell targets first second after pruned}
    (h : DeploymentInvariant.Inv decks g)
    (effect : InteractionEffects.Effects (InteractionStack.popped g rest) targets first second after)
    (post : Post after spell pruned) :
    (∀ c ∈ (TwoDeck.abstract pruned).combat, CombatState.Entry (TwoDeck.abstract pruned) c) ∧
    ((TwoDeck.abstract pruned).combat.map TwoDeck.Combat.attacker).Nodup ∧
    ((TwoDeck.abstract pruned).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
  apply AdvancedPrunedEntries.retained_preserving h ?_ ?_ ?_ (combat effect post)
  · intro player q member
    obtain ⟨old,origin,shape⟩ := InteractionResolutionFrames.origin effect post player q member
    exact ⟨old,origin,AdvancedPrunedEntries.declaration (same shape)⟩
  · rw [frame effect post]
    rfl
  · intro phase
    rwa [frame effect post] at phase

end InteractionDamageCombat
