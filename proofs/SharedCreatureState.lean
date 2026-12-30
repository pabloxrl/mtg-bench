import SharedStateCore
import SharedCreatureCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedCreatureState
noncomputable section

def newborn (id : U8) (card : cards.Card) : Permanent :=
  ⟨id,card,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩

theorem catalog (card : cards.Card) (registered : card.val < 60)
    (damage : ∀ a b, (Mana.facts card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts card).ability ≠ .Spell p) (id : U8) :
    SharedStable.land (newborn id card) = true ∨
      (newborn id card).damage.val < (PermanentToughness.effective (newborn id card)).toNat := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      (∀ a b, facts.ability ≠ .Damage a b) → (∀ p, facts.ability ≠ .Spell p) →
      (i.val = 0 ∨ i.val = 7 ∨ i.val = 19 ∨ i.val = 37) ∨ 0 < facts.toughness.val := by
    intro i facts hf damage program
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;> subst facts
    all_goals first | decide | exact False.elim (damage _ _ rfl) | exact False.elim (program _ rfl)
  have result := all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered) damage program
  change (card.val = 0 ∨ card.val = 7 ∨ card.val = 19 ∨ card.val = 37) ∨ 0 < (Mana.facts card).toughness.val at result
  rcases result with land | positive
  · left
    rcases land with h | h | h | h <;> simp [SharedStable.land,newborn] <;> omega
  · right
    simpa [newborn,PermanentToughness.effective,PermanentToughness.printed,spells.Temporary.NONE] using positive

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (before : SharedStateCore.Core decks g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (ordinary : spell.ability = none) (top : g.stack.val = rest.val ++ [spell])
    (damage : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedStateCore.Core decks r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  have bounds := SharedRecipeReadiness.deaths decks g before.toRecipe
  have room : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max := by
    have bound : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length ≤ 240 := by
      cases spell.controller
      · exact bounds.boards 0
      · exact bounds.boards 1
    have big : 240 < Usize.max := by scalar_tac
    omega
  have identityRoom : g.next_id.val < 255 := by have := before.recipe.1; omega
  have pendingRoom : g.triggers.pending.length < Usize.max := by have := bounds.room; omega
  apply WP.spec_mono (WP.spec_and
    (SharedCreatureCore.ready decks g before.toObjects rest spell ordinary top damage program)
    (InteractionResolution.creature_resolves_expanded (InteractionStack.popped g rest) spell ordinary registered damage program room identityRoom pendingRoom))
  rintro r ⟨objects,board,next,batch,nextId,added,pending,active,state⟩
  have good : ∀ p ∈ board.val,
      (SharedStable.land p = true ∨ p.damage.val < (PermanentToughness.effective p).toNat) ∧
      (SharedStable.land p = true → p.damage.val = 0) := by
    intro p member
    rw [added] at member
    rcases List.mem_append.mp member with prior | new
    · cases controller : spell.controller
      · exact ⟨before.stable 0 p (by simpa [InteractionStack.popped,TwoDeck.atPlayer,TwoDeck.player,controller] using prior),
          before.lands 0 p (by simpa [InteractionStack.popped,TwoDeck.atPlayer,TwoDeck.player,controller] using prior)⟩
      · exact ⟨before.stable 1 p (by simpa [InteractionStack.popped,TwoDeck.atPlayer,TwoDeck.player,controller] using prior),
          before.lands 1 p (by simpa [InteractionStack.popped,TwoDeck.atPlayer,TwoDeck.player,controller] using prior)⟩
    · rw [List.mem_singleton.mp new]
      exact ⟨catalog spell.card registered damage program g.next_id,fun _ => rfl⟩
  refine ⟨objects,?_,?_⟩
  all_goals
    rw [state]
    intro i p member
    fin_cases i <;> cases controller : spell.controller <;>
      simp [InteractionStack.popped,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] at member ⊢
  all_goals first
    | simpa using (good p member).1
    | simpa using (good p member).2
    | simpa using before.stable 0 p member
    | simpa using before.stable 1 p member
    | simpa using before.lands 0 p member
    | simpa using before.lands 1 p member

#print axioms catalog
#print axioms resolves
end
end SharedCreatureState
