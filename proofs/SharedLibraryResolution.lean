import SharedLibraryFrames
import SharedResolveCore
import SharedStateCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedLibraryResolution
open ActivatedLibraryFrames

theorem ordinary_post (g r : Game) (spell : StackSpell) (effect : SharedOrdinaryPost.Post g spell r) : Retained g r := by
  obtain ⟨grave,added,post⟩ := effect
  apply trans g {g with seats := SpellPost.seated g spell grave} r ?_ (SharedLibraryFrames.cleanup _ _ post)
  refine ⟨rfl,rfl,?_⟩
  intro i
  fin_cases i <;> cases controller : spell.controller <;>
    simp [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]

theorem damage_effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) : Retained g after := by
  cases targets with
  | None => subst after; exact unchanged g
  | One target => exact damage g after target first effect
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact trans g middle after (damage g middle a first one) (damage middle after b second two)

/-- Response spells and captured abilities retain the mandatory-draw
clock through monotone library depletion. All six instruction families are included. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Retained g r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    have domain := SharedProgramStable.ability_domain decks g rest spell p id payload top before stable lands combat blockers
    rw [ActivatedResolution.dispatch _ spell id p payload]
    apply WP.spec_mono (SharedAbilityPost.resolves _ spell p id payload domain)
    rintro r ⟨after,failed,pruned,effects,post,state⟩
    have first := SharedLibraryFrames.executed _ after spell p _ _ failed effects
    have second := SharedLibraryFrames.cleanup after pruned post
    rw [state]
    exact trans g pruned _ (trans g after pruned ⟨first.turn,first.point,first.library⟩ second) (finish pruned spell.controller failed)
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p =>
      have domain := SharedProgramStable.ordinary_domain decks g rest spell p payload definition top before stable lands combat blockers
      rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
      apply WP.spec_mono (SharedOrdinaryPost.resolves _ spell p payload domain)
      rintro r ⟨after,failed,pruned,effects,post,state⟩
      have first := SharedLibraryFrames.executed _ after spell p _ _ failed effects
      have second := ordinary_post after pruned spell post
      rw [state]
      exact trans g pruned _ (trans g after pruned ⟨first.turn,first.point,first.library⟩ second) (finish pruned spell.controller failed)
    case Damage first second =>
      have domain := SharedDamageReady.composition decks g rest spell first second payload top before
        (SharedDamageStable.ready decks g spell first second before registered definition stable lands) combat blockers
      apply WP.spec_mono (SharedDamagePost.resolves _ spell first second payload registered definition domain)
      rintro r ⟨after,pruned,effects,post,state⟩
      have initial := damage_effects _ after spell.targets first second effects
      rw [state]
      exact trans g pruned _ (trans g after pruned ⟨initial.turn,initial.point,initial.library⟩ (ordinary_post after pruned spell post))
        (legacy_finish pruned)
    all_goals
      have bounds := SharedRecipeReadiness.deaths decks g before.toRecipe
      have boardRoom : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max := by
        have all : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length ≤ 240 := by
          cases spell.controller
          · exact bounds.boards 0
          · exact bounds.boards 1
        have big : 240 < Usize.max := by scalar_tac
        omega
      have idRoom : g.next_id.val < 255 := by have cap := before.recipe.1; omega
      have pendingRoom : g.triggers.pending.length < Usize.max := by have room := bounds.room; omega
      apply WP.spec_mono (InteractionResolution.creature_resolves_expanded (InteractionStack.popped g rest) spell payload registered
        (by intro a b; simp [definition]) (by intro p; simp [definition]) boardRoom idRoom pendingRoom)
      rintro r ⟨board,next,batch,nextId,appended,pending,active,result⟩
      rw [result]
      refine ⟨rfl,rfl,?_⟩
      intro i
      fin_cases i <;> cases controller : spell.controller <;>
        simp [InteractionStack.popped,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]

@[step] theorem clock (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedStateCore.Core decks g)
    (bounded : ActivatedDrawClock.Bounded g) (live : g.outcome = none)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedDrawClock.Bounded r ⦄ := by
  apply WP.spec_mono (resolves decks g rest spell top before.toObjects before.stable before.lands combat blockers)
  exact fun r frame => ActivatedLibraryFrames.clock g r bounded live frame

#print axioms resolves
#print axioms clock
end SharedLibraryResolution
