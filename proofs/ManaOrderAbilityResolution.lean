import ManaOrderProgramTransport
import SpellPostBridge

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderAbilityResolution
open ManaOrder ManaObservation ManaOrderCleanup ManaOrderSpellTransport

/-- Shared damage preserves comparison of interchangeable basic-land taps. -/
theorem damage {g h a b target amount} (same : State g h)
    (left : SpellDamage.Effect g target amount a)
    (right : SpellDamage.Effect h target amount b) : State a b := by
  cases target with
  | Player p =>
    obtain ⟨la,hla,rfl⟩ := left
    obtain ⟨lb,hlb,rfl⟩ := right
    have old : Seats (TwoDeck.atPlayer g.seats (TwoDeck.player p))
      (TwoDeck.atPlayer h.seats (TwoDeck.player p)) := seats same p
    have life : la = lb := UScalar.eq_of_val_eq (by rw [hla,hlb,old.life])
    exact replaced same p {old with life := life}
  | Creature id =>
    simp only [SpellDamage.Effect,← target_legal_equal same .AnyTarget (.Creature id)] at left right
    split at left
    · rename_i valid
      simp only [valid,↓reduceIte] at right
      obtain ⟨s0,s1,rfl,h0,h1⟩ := left
      obtain ⟨t0,t1,rfl,k0,k1⟩ := right
      exact pair same (damaged_seat (seats same .One) h0 k0) (damaged_seat (seats same .Two) h1 k1)
    · rename_i invalid
      simp only [invalid,↓reduceIte] at right
      rw [left,right]
      exact same

/-- Registered captured programs use the shared instruction relation and the
    captured controller/targets; no source lookup occurs at resolution. -/
theorem executed {g h a b spell program fa fb} (same : State g h)
    (selected : ActivatedRegistry.SelectedProgram program)
    (left : SpellProgram.Executed g a spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) fa)
    (right : SpellProgram.Executed h b spell program
      (SpellTargets.slotLegal h program spell.targets .First)
      (SpellTargets.slotLegal h program spell.targets .Second) fb) : State a b ∧ fa = fb := by
  have first := ManaOrderProgramTransport.slot_equal same program spell.targets .First
  have second := ManaOrderProgramTransport.slot_equal same program spell.targets .Second
  rw [← first,← second] at right
  unfold SpellProgram.Executed at left right
  split at left
  · rename_i enabled
    simp only [enabled,↓reduceIte] at right
    obtain ⟨middle,failed,head,tail⟩ := left
    obtain ⟨middle',failed',head',tail'⟩ := right
    simp only [selected.1] at tail tail'
    rw [tail.1,tail'.1,tail.2,tail'.2]
    rcases selected.2 with ⟨targets,instruction⟩ | ⟨targets,instruction⟩
    · simp only [instruction,SpellInstruction.Effect] at head head'
      refine ⟨?_,head.1.trans head'.1.symm⟩
      split at head
      · rename_i absent
        simp only [absent] at head'
        rw [head.2,head'.2]
        exact same
      · rename_i target chosen
        simp only [chosen] at head'
        exact damage same head.2 head'.2
    · exact ManaOrderProgramTransport.draw same
        (by simpa only [instruction] using head)
        (by simpa only [instruction] using head')
  · rename_i disabled
    simp only [disabled,↓reduceIte] at right
    rw [left.1,right.1,left.2,right.2]
    exact ⟨same,rfl⟩

/-- Ability cleanup only removes lethal permanents and prunes combat; it does
    not append a physical spell card to a graveyard. -/
theorem post {g h a b} (same : State g h)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (cards' : ∀ i : Fin 2, ∀ p ∈ h.seats.val[i.val].board.val, p.card.val < 52)
    (left : ActivatedPost.Post g a) (right : ActivatedPost.Post h b) : State a b := by
  obtain ⟨s0,s1,h0,h1,frame,combat⟩ := left
  obtain ⟨t0,t1,k0,k1,frame',combat'⟩ := right
  have removed {s t x y} (old : Seats s t)
      (left : InteractionResolutionState.Removed s x)
      (right : InteractionResolutionState.Removed t y) : Seats x y := by
    refine ⟨left.1.trans (old.life.trans right.1.symm),left.2.1.trans (old.hand.trans right.2.1.symm),
      left.2.2.1.trans (old.library.trans right.2.2.1.symm),?_,?_,?_⟩
    · apply alloc.vec.Vec.ext
      rw [left.2.2.2.1,right.2.2.2.1,old.graveyard,(ManaOrder.survivors old.board (Array.repeat 240#usize false)).2]
    · rw [left.2.2.2.2,right.2.2.2.2]
      exact (ManaOrder.survivors old.board (Array.repeat 240#usize false)).1
    · rw [left.2.2.2.2,right.2.2.2.2]
      exact ManaColorOrder.survivors old.colors (Array.repeat 240#usize false)
  have zero := removed (seats same .One) (SpellPostBridge.removed h0 (cards 0))
    (SpellPostBridge.removed k0 (cards' 0))
  have one := removed (seats same .Two) (SpellPostBridge.removed h1 (cards 1))
    (SpellPostBridge.removed k1 (cards' 1))
  have cleared : State (ActivatedPost.cleared g s0 s1) (ActivatedPost.cleared h t0 t1) := pair same zero one
  have entries := ManaOrderCombatState.entries cleared g.combat.val
  have equal : a.combat = b.combat := by
    apply alloc.vec.Vec.ext
    apply ManaOrderCombatState.combat_list
    rw [combat,combat',entries,same.combat]
  rw [frame,frame']
  exact {cleared with combat := equal}

#print axioms executed
#print axioms post
end ManaOrderAbilityResolution
