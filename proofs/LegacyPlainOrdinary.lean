import LegacyPlain

open Aeneas Aeneas.Std mtg_engine
namespace LegacyPlainOrdinary
open LegacyPlain (Plain)

theorem seated (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) (plain : Plain g) :
    Plain {g with seats := SpellPost.seated g spell grave} := by
  have boards : ∀ i : Fin 2, (SpellPost.seated g spell grave).val[i.val].board = g.seats.val[i.val].board := by
    intro i
    fin_cases i <;> cases controller : spell.controller <;>
      simp [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]
  constructor <;> intro i p hp
  · change p ∈ (SpellPost.seated g spell grave).val[i.val].board.val at hp
    rw [boards i] at hp
    exact plain.1 i p hp
  · change p ∈ (SpellPost.seated g spell grave).val[i.val].board.val at hp
    rw [boards i] at hp
    exact plain.2 i p hp

theorem post (g pruned : Game) (spell : StackSpell) (plain : Plain g)
    (effect : SpellPost.Post g spell pruned) : Plain pruned := by
  obtain ⟨grave,s0,s1,added,h0,h1,frame,combat⟩ := effect
  exact LegacyPlain.post {g with seats := SpellPost.seated g spell grave} pruned
    (seated g spell grave plain) ⟨s0,s1,h0,h1,frame,combat⟩

@[step] theorem resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none) (registered : spell.card.val < 52)
    (definition : (Mana.facts spell.card).ability = .Spell program)
    (domain : SpellPost.Composition g spell program) (plain : Plain g) :
    Game.resolve_spell g spell ⦃ r => Plain r ⦄ := by
  have shape := SpellRegistry.program_shape spell.card registered program definition
  have counters : SpellCounterBound.Program program :=
    ⟨SpellCounterBound.supported _ shape.2,by intro i h; simp [shape.1] at h⟩
  rw [SpellProgram.dispatch g spell program ordinary registered definition]
  apply WP.spec_mono (SpellPost.resolve g spell program ordinary domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,executed,cleaned,state⟩
  have afterPlain : Plain after :=
    ⟨SpellPhysical.preserved g after spell program _ _ failed
      (SpellNoAllocation.ordinary spell.card registered program definition) plain.1 executed,
     SpellCounterBound.preserved 0 g after spell program _ _ failed counters plain.2 executed⟩
  have prunedPlain := post after pruned spell afterPlain cleaned
  rw [state]
  simp only [SpellProgram.finish]
  split_ifs <;> exact prunedPlain

#print axioms resolves
end LegacyPlainOrdinary
