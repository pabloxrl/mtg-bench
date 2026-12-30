import SpellResource

open Aeneas Aeneas.Std mtg_engine
namespace SpellResourcePost
open SpellResource

def Nonnegative (g : Game) : Prop :=
  ∀ p ∈ objects g, 0 ≤ p.temporary.power.val ∧ 0 ≤ p.temporary.toughness.val

structure Growth (g after : Game) (amount : Nat) : Prop where
  nonnegative : Nonnegative after
  power : power after ≤ power g + amount
  toughness : toughness after ≤ toughness g + amount
  grave : graveCredit g ≤ graveCredit after

theorem unchanged (g : Game) (positive : Nonnegative g) : Growth g g 0 := by
  exact ⟨positive,by simp,by simp,le_refl _⟩

theorem removed (g after : Game) (positive : Nonnegative g)
    (sub : (objects after).Sublist (objects g)) (grave : graveCredit g ≤ graveCredit after) :
    Growth g after 0 := by
  refine ⟨fun p hp => positive p (sub.subset hp),?_,?_,grave⟩
  · simpa [power] using sum_sublist _ _ (fun p => p.temporary.power.val) sub
      (fun p hp => (positive p hp).1)
  · simpa [toughness] using sum_sublist _ _ (fun p => p.temporary.toughness.val) sub
      (fun p hp => (positive p hp).2)

theorem post_objects (g after : Game) (spell : StackSpell) (h : SpellPost.Post g spell after) :
    (objects after).Sublist (objects g) := by
  obtain ⟨grave,s0,s1,hgrave,h0,h1,hframe,hcombat⟩ := h
  have sub0 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    (SpellPost.seated g spell grave).val[0].board.val
  have sub1 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    (SpellPost.seated g spell grave).val[1].board.val
  rw [← h0.2.2.2.2] at sub0
  rw [← h1.2.2.2.2] at sub1
  rw [hframe]
  cases hc : spell.controller
  all_goals
    simpa [objects,SpellPost.cleared,SpellPost.seated,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc] using sub0.append sub1

theorem post_credit (g after : Game) (spell : StackSpell) (h : SpellPost.Post g spell after) :
    graveCredit g + credit spell.card ≤ graveCredit after := by
  obtain ⟨grave,s0,s1,hgrave,h0,h1,hframe,hcombat⟩ := h
  have zero := h0.2.2.2.1
  have one := h1.2.2.2.1
  rw [hframe]
  cases hc : spell.controller
  all_goals
    simp [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,
      Array.set_val_eq,hc,hgrave] at zero one
    simp [graveCredit,SpellPost.cleared,SpellPost.seated,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc,credits,zero,one]
    omega

theorem post (g after : Game) (spell : StackSpell) (h : SpellPost.Post g spell after)
    (positive : Nonnegative g) : Growth g after 0 := by
  apply removed g after positive (post_objects g after spell h)
  have cap := post_credit g after spell h
  omega

theorem finish (g : Game) (controller : Player) (failed : Bool) (positive : Nonnegative g) :
    Growth g (SpellProgram.finish g controller failed) 0 := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨positive,by simp [power,objects],by simp [toughness,objects],le_refl _⟩

#print axioms post
#print axioms post_credit
end SpellResourcePost
