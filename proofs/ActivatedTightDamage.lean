import ActivatedCombatTotals

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTightDamage
open ActivatedDamageBound

def Tight (g : Game) : Prop :=
  ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.damage.val ≤ 24

theorem survivor_tight (board : List Permanent) (dt : Array Bool 80#usize)
    (cards : ∀ p ∈ board, p.card.val < 52)
    (temporary : ∀ p ∈ board, SpellTemporaryBounds.Stats 18 p)
    (lands : ∀ p ∈ board, SpellTargets.land (Mana.facts p.card).card_type = true → p.damage.val = 0)
    (p : Permanent) (member : p ∈ SpellStateBased.survivors dt board) :
    p.damage.val ≤ 24 := by
  obtain ⟨present,alive⟩ := List.mem_filter.mp member
  have base := SpellRegistry.base_toughness p.card (cards p present)
  have stats := temporary p present
  by_cases land : SpellTargets.land (Mana.facts p.card).card_type = true
  · rw [lands p present land]
    decide
  · have notLand : SpellTargets.land (Mana.facts p.card).card_type = false := Bool.eq_false_iff.mpr land
    simp [SpellStateBased.dead, notLand] at alive
    simp only [SpellTemporaryBounds.Stats] at stats
    have bound := alive.1
    omega

theorem post (g pruned : Game) (h : ActivatedPost.Post g pruned)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (temporary : SpellTemporaryBounds.Bounded 18 g) (lands : LandsZero g) : Tight pruned := by
  obtain ⟨s0,s1,h0,h1,hframe,hcombat⟩ := h
  have b0 := survivor_tight g.seats.val[0].board.val (Array.repeat 80#usize false)
    (cards 0) (temporary 0) (lands 0)
  have b1 := survivor_tight g.seats.val[1].board.val (Array.repeat 80#usize false)
    (cards 1) (temporary 1) (lands 1)
  rw [← h0.2.2.2.2] at b0
  rw [← h1.2.2.2.2] at b1
  rw [hframe]
  intro i
  fin_cases i <;> simp [ActivatedPost.cleared,Array.set_val_eq]
  · exact b0
  · exact b1


theorem resolver_bound (g : Game) (tight : Tight g) (player : Player)
    (p : Permanent) (member : p ∈ (AdvancedResolve.seatAt g player).board.val) : p.damage.val ≤ 240 := by
  have bound : p.damage.val ≤ 24 := by
    cases player
    · exact tight 0 p member
    · exact tight 1 p member
  omega

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Tight g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h i p member
  have empty : g.seats.val[i.val].board.val = [] := (h.seats i).board
  rw [empty] at member
  contradiction

theorem ordinary_post (g pruned : Game) (spell : StackSpell) (h : SpellPost.Post g spell pruned)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (temporary : SpellTemporaryBounds.Bounded 18 g) (lands : LandsZero g) : Tight pruned := by
  obtain ⟨grave,s0,s1,_,h0,h1,frame,combat⟩ := h
  let added : Game := {g with seats := SpellPost.seated g spell grave}
  apply post added pruned ⟨s0,s1,h0,h1,frame,combat⟩
  · intro i
    simpa only [added,ActivatedDamagePost.seated_board] using cards i
  · intro i
    simpa only [added,ActivatedDamagePost.seated_board] using temporary i
  · intro i
    simpa only [added,ActivatedDamagePost.seated_board] using lands i

#print axioms initialized
#print axioms ordinary_post
#print axioms survivor_tight
#print axioms post
#print axioms resolver_bound
end ActivatedTightDamage
