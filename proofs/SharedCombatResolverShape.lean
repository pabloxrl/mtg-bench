import SharedCombatPruning
import SharedCombatObjectResolver
import SharedCombatExtension

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatResolverShape

 def Extended (g r : Game) : Prop := r.active = g.active ∧ r.combat = g.combat ∧
    ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SharedCombatContinuity.key).Sublist
      (r.seats.val[i.val].board.val.map SharedCombatContinuity.key)

 def Shape (g r : Game) : Prop := SharedCombatPruning.Pruned g r ∨ Extended g r

 theorem damage_effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) :
    after.active = g.active ∧ after.combat = g.combat := by
  have single (g r : Game) (target : Target) (amount : U16) (e : SpellDamage.Effect g target amount r) :
      r.active = g.active ∧ r.combat = g.combat := by
    have frame := (SpellConservation.damage g r target amount e).1
    rw [frame]; exact ⟨rfl,rfl⟩
  cases targets with
  | None => subst after; exact ⟨rfl,rfl⟩
  | One target => exact single g after target first effect
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    have x := single g middle a first one
    have y := single middle after b second two
    exact ⟨y.1.trans x.1,y.2.trans x.2⟩

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Shape g r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    have domain := SharedProgramStable.ability_domain decks g rest spell p id payload top before stable lands combat blockers
    rw [ActivatedResolution.dispatch _ spell id p payload]
    apply WP.spec_mono (SharedCombatPruning.ability _ spell p id payload domain)
    exact fun r h => Or.inl h
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p =>
      have domain := SharedProgramStable.ordinary_domain decks g rest spell p payload definition top before stable lands combat blockers
      rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
      apply WP.spec_mono (SharedCombatPruning.ordinary _ spell p payload domain)
      exact fun r h => Or.inl h
    case Damage first second =>
      have domain := SharedDamageReady.composition decks g rest spell first second payload top before
        (SharedDamageStable.ready decks g spell first second before registered definition stable lands) combat blockers
      apply WP.spec_mono (SharedDamagePost.resolves _ spell first second payload registered definition domain)
      rintro r ⟨after,pruned,effects,post,state⟩
      have initial := damage_effects _ after spell.targets first second effects
      have final := SharedCombatPruning.before_frame g after pruned
        (SharedCombatPruning.ordinary_cleanup after pruned spell post) initial.1 initial.2
      rw [state]
      simp only [InteractionDamageResolution.finish]
      split_ifs <;> exact Or.inl (SharedCombatPruning.after_frame g pruned _ final rfl rfl rfl)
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
      refine Or.inr ⟨rfl,rfl,?_⟩
      intro i
      fin_cases i <;> cases controller : spell.controller <;>
        simp [InteractionStack.popped,OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,controller] at appended ⊢
      all_goals rw [appended,List.map_append]; exact List.sublist_append_left _ _

@[step] theorem membership (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240)
    (valid : SharedCombatMembership.Valid g) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedCombatMembership.Valid r ⦄ := by
  apply WP.spec_mono (WP.spec_and (resolves decks g rest spell top before stable lands combat blockers)
    (SharedCombatObjectResolver.resolves decks g rest spell top before stable lands combat blockers))
  rintro r ⟨shape,continuity⟩
  rcases shape with pruned | extended
  · exact SharedCombatMembership.pruned g r valid before.resources.1 continuity.1 pruned.1 pruned.2
  · exact SharedCombatExtension.preserves g r valid extended.2.2 extended.1 extended.2.1

#print axioms resolves
#print axioms membership
end SharedCombatResolverShape
