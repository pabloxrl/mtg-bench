import SharedBoardTypeProgram
import SharedResolveCore
import SharedStateCore
import SharedCreatureState

open Aeneas Aeneas.Std mtg_engine
namespace SharedBoardTypeResolver
open SharedBoardTypeFrames

theorem newborn (card : cards.Card) (registered : card.val < 60)
    (damage : ∀ a b, (Mana.facts card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts card).ability ≠ .Spell p) (id : U8) :
    key (SharedCreatureState.newborn id card) = true := by
  have stable := SharedCreatureState.catalog card registered damage program id
  simpa [SharedCreatureState.newborn,SharedStable.land,PermanentToughness.effective,
    PermanentToughness.printed,PermanentToughness.catalog card registered,spells.Temporary.NONE,
    key,allowed,or_assoc] using stable

theorem allocated (g : Game) (controller : Player) (board : alloc.vec.Vec Permanent)
    (p : Permanent) (before : Valid g) (fresh : key p = true)
    (added : board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).board.val ++ [p]) :
    Valid {g with seats := g.seats.set (OpeningTransition.actorIndex controller) {TwoDeck.atPlayer g.seats (TwoDeck.player controller) with board}} := by
  intro i q member
  fin_cases i <;> cases hc : controller <;>
    simp [OpeningTransition.actorIndex,Array.set_val_eq,added,TwoDeck.atPlayer,TwoDeck.player,hc] at member
  · rcases member with old | rfl
    · exact before 0 q old
    · exact fresh
  · exact before 0 q member
  · exact before 1 q member
  · rcases member with old | rfl
    · exact before 1 q old
    · exact fresh

theorem damage_effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) (before : Valid g) : Valid after := by
  cases targets with
  | None => subst after; exact before
  | One target => exact retained g after before (damage g after target first effect)
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact retained middle after (retained g middle before (damage g middle a first one))
      (damage middle after b second two)

/-- Every actual resolver branch preserves the token-aware battlefield type
condition required when positive temporary toughness expires at cleanup. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (typed : Valid g) (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Valid r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    have domain := SharedProgramStable.ability_domain decks g rest spell p id payload top before stable lands combat blockers
    rw [ActivatedResolution.dispatch _ spell id p payload]
    exact SharedBoardTypeProgram.ability _ spell p id payload domain typed
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p =>
      have domain := SharedProgramStable.ordinary_domain decks g rest spell p payload definition top before stable lands combat blockers
      rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
      exact SharedBoardTypeProgram.ordinary _ spell p payload domain typed
    case Damage first second =>
      have domain := SharedDamageReady.composition decks g rest spell first second payload top before
        (SharedDamageStable.ready decks g spell first second before registered definition stable lands) combat blockers
      apply WP.spec_mono (SharedDamagePost.resolves _ spell first second payload registered definition domain)
      rintro r ⟨after,pruned,effects,post,state⟩
      have initial := damage_effects _ after spell.targets first second effects typed
      have final := SharedBoardTypeProgram.ordinary_cleanup after pruned spell post initial
      rw [state]
      simp only [InteractionDamageResolution.finish]
      split_ifs <;> exact final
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
      have fresh := newborn spell.card registered (by intro a b; simp [definition]) (by intro p; simp [definition]) g.next_id
      have types := allocated (InteractionStack.popped g rest) spell.controller board
        (SharedCreatureState.newborn g.next_id spell.card) typed fresh appended
      rw [result]
      exact types

#print axioms newborn
#print axioms resolves
end SharedBoardTypeResolver
