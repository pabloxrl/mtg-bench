import SharedStateCore
import SharedDamageStable

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageState

theorem effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after)
    (before : SharedLandFrames.Valid g) (resources : SharedDamageResources.Bundle g)
    (provenance : SharedDamageProvenance.Bundle g) : SharedLandFrames.Valid after := by
  cases targets with
  | None => subst after; exact before
  | One target => exact SharedLandInstruction.damage g after target first effect before resources.resources.1 provenance.board
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    have lands := SharedLandInstruction.damage g middle a first one before resources.resources.1 provenance.board
    have rs := SharedDamageResources.damage g middle a first one resources
    have ps := SharedDamageProvenance.damage g middle a first one provenance
    exact SharedLandInstruction.damage middle after b second two lands rs.resources.1 ps.board

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none)
    (definition : (Mana.facts spell.card).ability = .Damage first second)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedStateCore.Core decks g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedStateCore.Core decks r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  have domain := SharedDamageReady.composition decks g rest spell first second ordinary top before.toObjects
    (SharedDamageStable.ready decks g spell first second before.toObjects registered definition before.stable before.lands) combat blockers
  apply WP.spec_mono (WP.spec_and
    (SharedDamageCore.resolves decks g rest spell first second ordinary definition top before.toObjects domain)
    (SharedDamagePost.resolves _ spell first second ordinary registered definition domain))
  rintro r ⟨objects,after,pruned,effect,post,state⟩
  have resources := SharedDamageResources.popped g rest spell top
    ⟨before.resources,before.recipe,before.events,before.temporary⟩
  have provenance : SharedDamageProvenance.Bundle (InteractionStack.popped g rest) :=
    ⟨before.board,before.pending,SharedPayload.popped g.stack.val rest.val spell before.payloads top,before.origins⟩
  have lands := SharedLandProgram.ordinary_cleanup after pruned spell post
    (effects _ after spell.targets first second effect ((SharedLandInstruction.valid_iff g).mpr before.lands) resources provenance)
  have stable := SharedStablePost.ordinary_cleanup after pruned spell post
  refine ⟨objects,?_,?_⟩
  · rw [state]
    simp only [InteractionDamageResolution.finish]
    split_ifs <;> exact stable
  · rw [state]
    have bound := (SharedLandInstruction.valid_iff pruned).mp lands
    simp only [InteractionDamageResolution.finish]
    split_ifs <;> exact bound

#print axioms resolves
end SharedDamageState
