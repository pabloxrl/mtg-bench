import SpellDestroy
import TriggerEventEffect

open Aeneas Aeneas.Std mtg_engine
namespace SharedDestroyStep
open SpellDestroy
noncomputable section

/-- Destruction captures the physical source before its graveyard movement. -/
@[step] theorem physical_matching_step (g : Game) (id : U8) (seat n : Usize)
    (survivors : alloc.vec.Vec Permanent)
    (hi : seat.val < 2)
    (hn : n.val < ((seatAt g seat hi)).board.length)
    (hb : ((seatAt g seat hi)).board.length ≤ 240)
    (hg : ((seatAt g seat hi)).graveyard.length < 280)
    (hit : (((seatAt g seat hi)).board.val[n.val]'hn).id = id)
    (hc : ∀ p ∈ (seatAt g seat hi).board.val, p.card.val < 60)
    (room : g.triggers.pending.length < Usize.max)
    (physical : ((seatAt g seat hi).board.val[n.val]).token = none) :
    spells.Game.destroy_target_loop0_loop0.body id seat (owner seat) g survivors n ⦃ r =>
      ∃ (grave : alloc.vec.Vec cards.Card) (next : Usize) (batch : triggers.Batch),
        grave.val = ((seatAt g seat hi)).graveyard.val ++
          [(((seatAt g seat hi)).board.val[n.val]'hn).card] ∧
        next.val = n.val + 1 ∧
        batch.pending.val = g.triggers.pending.val ++ TriggerEventEffect.emitted
          (((seatAt g seat hi)).board.val[n.val]).card (owner seat) id .Dies ∧
        r = .cont ({g with triggers := batch,seats := g.seats.set seat {((seatAt g seat hi)) with graveyard := grave}}, survivors, next) ⦄ := by
  unfold spells.Game.destroy_target_loop0_loop0.body
  step as ⟨s,hs⟩
  have he : s = (seatAt g seat hi) := by simpa [seatAt] using hs
  subst s
  have hlt : n < alloc.vec.Vec.len ((seatAt g seat hi)).board := by scalar_tac
  simp only [seatAt] at hlt
  simp only [hlt, ↓reduceIte]
  step as ⟨p,hp⟩
  have hep : p = ((seatAt g seat hi)).board.val[n.val]'hn := by simpa [seatAt] using hp
  rw [Mana.clone_permanent]
  have hcard := hc ((seatAt g seat hi).board.val[n.val]'hn) (List.getElem_mem _)
  simp only [seatAt] at hep hit hcard physical
  simp only [bind_ok, hep, hit, physical, Option.isNone_none, ↓reduceIte]
  have capture := TriggerEventEffect.capture g (owner seat) id
    (((seatAt g seat hi)).board.val[n.val]).card .Dies hcard room
  simp only [seatAt] at capture
  step with capture as ⟨after,batch,result,pending,active⟩
  rw [result]
  step as ⟨s,back,hs,hback⟩
  have he : s = (seatAt g seat hi) := by simpa [seatAt] using hs
  subst s
  step as ⟨grave,hgrave⟩
  step as ⟨next,hnext⟩
  exact ⟨grave,next,batch,hgrave,hnext,pending,by simp only [hback, seatAt]⟩


@[step] theorem matching_step (g : Game) (id : U8) (seat n : Usize)
    (survivors : alloc.vec.Vec Permanent) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (hb : (seatAt g seat hi).board.length ≤ 240)
    (hg : (seatAt g seat hi).graveyard.length < 280)
    (hit : ((seatAt g seat hi).board.val[n.val]).id = id)
    (hc : ∀ p ∈ (seatAt g seat hi).board.val, p.card.val < 60)
    (room : g.triggers.pending.length < Usize.max) :
    spells.Game.destroy_target_loop0_loop0.body id seat (owner seat) g survivors n ⦃ r =>
      ∃ (grave : alloc.vec.Vec cards.Card) (next : Usize) (batch : triggers.Batch),
        grave.val = (seatAt g seat hi).graveyard.val ++
          (if ((seatAt g seat hi).board.val[n.val]).token.isNone then
            [((seatAt g seat hi).board.val[n.val]).card] else []) ∧
        next.val = n.val + 1 ∧
        batch.pending.val = g.triggers.pending.val ++
          (if ((seatAt g seat hi).board.val[n.val]).token.isNone then
            TriggerEventEffect.emitted ((seatAt g seat hi).board.val[n.val]).card (owner seat) id .Dies else []) ∧
        r = .cont ({g with triggers := batch,seats := g.seats.set seat {seatAt g seat hi with graveyard := grave}}, survivors, next) ⦄ := by
  cases ht : ((seatAt g seat hi).board.val[n.val]).token with
  | none =>
    simpa only [ht, Option.isNone_none, ↓reduceIte] using
      physical_matching_step g id seat n survivors hi hn hb hg hit hc room ht
  | some definition =>
    apply WP.spec_mono (TokenDestruction.matching_step g id seat n (owner seat) survivors hi hn hit
      (by change ((seatAt g seat hi).board.val[n.val]).token.isSome = true; simp [ht]))
    rintro r ⟨next,hnext,rfl⟩
    refine ⟨(seatAt g seat hi).graveyard,next,g.triggers,by simp [ht],hnext,by simp [ht],?_⟩
    have restore : g.seats.set seat (seatAt g seat hi) = g.seats := by
      exact Array.set_getElem_eq g.seats seat (by simpa [Array.length] using hi)
    simp [restore]

/-- Unselected objects retain all dynamic state and survivor order. -/
@[step] theorem other_step (g : Game) (id : U8) (seat n : Usize)
    (survivors : alloc.vec.Vec Permanent) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (hb : (seatAt g seat hi).board.length ≤ 240) (hsurv : survivors.length < 280)
    (miss : ((seatAt g seat hi).board.val[n.val]'hn).id ≠ id) :
    spells.Game.destroy_target_loop0_loop0.body id seat (owner seat) g survivors n ⦃ r =>
      ∃ (kept : alloc.vec.Vec Permanent) (next : Usize),
        kept.val = survivors.val ++ [(seatAt g seat hi).board.val[n.val]'hn] ∧
        next.val = n.val + 1 ∧ r = .cont (g, kept, next) ⦄ := by
  unfold spells.Game.destroy_target_loop0_loop0.body
  step as ⟨s,hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  subst s
  have hlt : n < alloc.vec.Vec.len (seatAt g seat hi).board := by scalar_tac
  simp only [seatAt] at hlt
  simp only [hlt, ↓reduceIte]
  step as ⟨p,hp⟩
  have hep : p = (seatAt g seat hi).board.val[n.val]'hn := by simpa [seatAt] using hp
  rw [Mana.clone_permanent]
  simp only [seatAt] at hep miss
  simp only [bind_ok, hep, miss, ↓reduceIte]
  step as ⟨kept,hkept⟩
  step as ⟨next,hnext⟩
  exact ⟨kept,next,hkept,hnext,rfl⟩

#print axioms physical_matching_step
#print axioms matching_step
#print axioms other_step
end
end SharedDestroyStep
