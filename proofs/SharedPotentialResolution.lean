import SharedPotentialFrames
import SharedResolveCore
import SharedStateCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedPotentialResolution
open SharedPotentialFrames
noncomputable section

theorem damage (g r : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount r) : Change g r := by
  have frame := (SpellConservation.damage g r target amount effect).1
  have same : r.next_id = g.next_id := by
    cases target with
    | Player player => obtain ⟨life,hl,rfl⟩ := effect; rfl
    | Creature id =>
      simp only [SpellDamage.Effect] at effect
      split_ifs at effect
      · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect; rfl
      · rw [effect]
  exact derived g r (SpellAllocation.damage g r target amount effect)
    (SharedPotentialGrowth.prior g r same (ActivatedPotentialResolution.damage g r target amount effect))
    (by rw [frame]) (by rw [frame])

theorem damage_effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) : Change g after := by
  cases targets with
  | None => subst after; exact unchanged g
  | One target => exact damage g after target first effect
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact trans g middle after (damage g middle a first one) (damage middle after b second two)

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Change g r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    have domain := SharedProgramStable.ability_domain decks g rest spell p id payload top before stable lands combat blockers
    rw [ActivatedResolution.dispatch _ spell id p payload]
    apply WP.spec_mono (SharedAbilityPost.resolves _ spell p id payload domain)
    rintro r ⟨after,failed,pruned,effects,post,state⟩
    have first := SharedPotentialFrames.executed _ after spell p _ _ failed effects
    have second := SharedPotentialFrames.cleanup after pruned post
    rw [state]
    exact trans g pruned _ (trans g after pruned (trans g (InteractionStack.popped g rest) after (popped g rest spell top) first) second) (finish pruned spell.controller failed)
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p =>
      have domain := SharedProgramStable.ordinary_domain decks g rest spell p payload definition top before stable lands combat blockers
      rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
      apply WP.spec_mono (SharedOrdinaryPost.resolves _ spell p payload domain)
      rintro r ⟨after,failed,pruned,effects,post,state⟩
      have first := SharedPotentialFrames.executed _ after spell p _ _ failed effects
      have second := SharedPotentialFrames.post after pruned spell post
      rw [state]
      exact trans g pruned _ (trans g after pruned (trans g (InteractionStack.popped g rest) after (popped g rest spell top) first) second) (finish pruned spell.controller failed)
    case Damage first second =>
      have domain := SharedDamageReady.composition decks g rest spell first second payload top before
        (SharedDamageStable.ready decks g spell first second before registered definition stable lands) combat blockers
      apply WP.spec_mono (SharedDamagePost.resolves _ spell first second payload registered definition domain)
      rintro r ⟨after,pruned,effects,post,state⟩
      have initial := damage_effects _ after spell.targets first second effects
      rw [state]
      exact trans g pruned _ (trans g after pruned (trans g (InteractionStack.popped g rest) after (popped g rest spell top) initial) (SharedPotentialFrames.post after pruned spell post))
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
      apply trans g (InteractionStack.popped g rest) _ (popped g rest spell top)
      cases controller : spell.controller <;>
        simp [Change,SharedPotential.potential,SharedPotential.unspent,InteractionStack.popped,
          OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller,
          appended,nextId,ActivatedPotential.credit] <;> omega

@[step] theorem budget (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedStateCore.Core decks g)
    (bounded : SharedPotential.Budget g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedPotential.Budget r ⦄ := by
  apply WP.spec_mono (resolves decks g rest spell top before.toObjects before.stable before.lands combat blockers)
  exact fun r frame => SharedPotentialFrames.budget g r bounded frame

#print axioms resolves
#print axioms budget
end
end SharedPotentialResolution
