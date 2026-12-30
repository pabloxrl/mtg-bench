import SharedCombatObjectProgram
import SharedBoardTypeResolver

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatObjectResolver
open SharedCombatObjectProgram

theorem damage (g r : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount r) : Frame g r := by
  have next : r.next_id = g.next_id := by
    cases target with
    | Player player => obtain ⟨life,hl,rfl⟩ := effect; rfl
    | Creature id =>
      simp only [SpellDamage.Effect] at effect
      split_ifs at effect
      · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect; rfl
      · rw [effect]
  exact ⟨SharedCombatObjectFrames.continuity g r (SharedCombatObjectFrames.damage g r target amount effect),by rw [next]⟩

theorem damage_effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) : Frame g after := by
  cases targets with
  | None => subst after; exact unchanged g
  | One target => exact damage g after target first effect
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact trans g middle after (damage g middle a first one) (damage middle after b second two)

theorem allocated (g : Game) (controller : Player) (board : alloc.vec.Vec Permanent)
    (p : Permanent) (identity : p.id = g.next_id)
    (added : board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).board.val ++ [p]) :
    SharedCombatMembership.Retained g
      {g with seats := g.seats.set (OpeningTransition.actorIndex controller) {TwoDeck.atPlayer g.seats (TwoDeck.player controller) with board}} := by
  intro player q member below
  have old : q ∈ (AdvancedSurvivors.board g player).val := by
    cases player <;> cases hc : controller <;>
      simp [AdvancedSurvivors.board,OpeningTransition.actorIndex,Array.set_val_eq,added,TwoDeck.atPlayer,TwoDeck.player,hc] at member ⊢
    · rcases member with old | same
      · exact old
      · rw [same,identity] at below; omega
    · exact member
    · exact member
    · rcases member with old | same
      · exact old
      · rw [same,identity] at below; omega
  exact ⟨q,old,rfl,rfl⟩

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Frame g r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  have popped : Frame g (InteractionStack.popped g rest) := boards g _ (fun _ => rfl) (le_refl _)
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    have domain := SharedProgramStable.ability_domain decks g rest spell p id payload top before stable lands combat blockers
    rw [ActivatedResolution.dispatch _ spell id p payload]
    apply WP.spec_mono (SharedCombatObjectProgram.ability _ spell p id payload domain)
    exact fun r h => trans g _ r popped h
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p =>
      have domain := SharedProgramStable.ordinary_domain decks g rest spell p payload definition top before stable lands combat blockers
      rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
      apply WP.spec_mono (SharedCombatObjectProgram.ordinary _ spell p payload domain)
      exact fun r h => trans g _ r popped h
    case Damage first second =>
      have domain := SharedDamageReady.composition decks g rest spell first second payload top before
        (SharedDamageStable.ready decks g spell first second before registered definition stable lands) combat blockers
      apply WP.spec_mono (SharedDamagePost.resolves _ spell first second payload registered definition domain)
      rintro r ⟨after,pruned,effects,post,state⟩
      have initial := trans g _ after popped (damage_effects _ after spell.targets first second effects)
      have final := trans g after pruned initial (ordinary_cleanup after pruned spell post)
      rw [state]
      simp only [InteractionDamageResolution.finish]
      split_ifs <;> exact trans g pruned _ final (boards pruned _ (fun _ => rfl) (le_refl _))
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
      have kept := allocated g spell.controller board (SharedCreatureState.newborn g.next_id spell.card) rfl appended
      rw [result]
      exact ⟨kept,by change g.next_id.val ≤ next.val; change next.val = g.next_id.val + 1 at nextId; omega⟩

#print axioms damage_effects
#print axioms allocated
#print axioms resolves
end SharedCombatObjectResolver
