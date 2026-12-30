import SharedLifeResolution

open Aeneas Aeneas.Std mtg_engine
namespace SharedResolutionFields

/-- Resolving changes game objects and outcomes, but not active-player identity
or the priority record installed by the checked second-pass operation. -/
def Frame (g r : Game) : Prop := r.active = g.active ∧ r.priority = g.priority

theorem trans (g middle r : Game) (one : Frame g middle) (two : Frame middle r) : Frame g r :=
  ⟨two.1.trans one.1,two.2.trans one.2⟩

theorem executed (g r : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Executed g r spell p first second failed) : Frame g r := by
  have frame := (SharedConservation.executed g r spell p first second failed effect).1
  rw [frame]; exact ⟨rfl,rfl⟩

theorem cleanup (g r : Game) (effect : SharedCleanup.Post g r) : Frame g r := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := removed
  rw [frame,state]; exact ⟨rfl,rfl⟩

theorem post (g r : Game) (spell : StackSpell) (effect : SharedOrdinaryPost.Post g spell r) : Frame g r := by
  obtain ⟨grave,added,post⟩ := effect
  exact trans g {g with seats := SpellPost.seated g spell grave} r ⟨rfl,rfl⟩ (cleanup _ _ post)

theorem damage (g r : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount r) : Frame g r := by
  have frame := (SpellConservation.damage g r target amount effect).1
  rw [frame]; exact ⟨rfl,rfl⟩

theorem damage_effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) : Frame g after := by
  cases targets with
  | None => subst after; exact ⟨rfl,rfl⟩
  | One target => exact damage g after target first effect
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact trans g middle after (damage g middle a first one) (damage middle after b second two)

theorem finish (g : Game) (controller : Player) (failed : Bool) : Frame g (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨rfl,rfl⟩

theorem legacy_finish (g : Game) : Frame g (InteractionDamageResolution.finish g) := by
  simp only [InteractionDamageResolution.finish]
  split_ifs <;> exact ⟨rfl,rfl⟩
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Frame (InteractionStack.popped g rest) r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    have domain := SharedProgramStable.ability_domain decks g rest spell p id payload top before stable lands combat blockers
    rw [ActivatedResolution.dispatch _ spell id p payload]
    apply WP.spec_mono (SharedAbilityPost.resolves _ spell p id payload domain)
    rintro r ⟨after,failed,pruned,effects,post,state⟩
    have first := executed _ after spell p _ _ failed effects
    have second := cleanup after pruned post
    rw [state]
    exact trans (InteractionStack.popped g rest) pruned _ (trans (InteractionStack.popped g rest) after pruned first second) (finish pruned spell.controller failed)
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p =>
      have domain := SharedProgramStable.ordinary_domain decks g rest spell p payload definition top before stable lands combat blockers
      rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
      apply WP.spec_mono (SharedOrdinaryPost.resolves _ spell p payload domain)
      rintro r ⟨after,failed,pruned,effects,post,state⟩
      have first := executed _ after spell p _ _ failed effects
      have second := SharedResolutionFields.post after pruned spell post
      rw [state]
      exact trans (InteractionStack.popped g rest) pruned _ (trans (InteractionStack.popped g rest) after pruned first second) (finish pruned spell.controller failed)
    case Damage first second =>
      have domain := SharedDamageReady.composition decks g rest spell first second payload top before
        (SharedDamageStable.ready decks g spell first second before registered definition stable lands) combat blockers
      apply WP.spec_mono (SharedDamagePost.resolves _ spell first second payload registered definition domain)
      rintro r ⟨after,pruned,effects,post,state⟩
      have initial := damage_effects _ after spell.targets first second effects
      rw [state]
      exact trans (InteractionStack.popped g rest) pruned _ (trans (InteractionStack.popped g rest) after pruned initial (SharedResolutionFields.post after pruned spell post))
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
      exact ⟨rfl,rfl⟩

#print axioms resolves
end SharedResolutionFields
