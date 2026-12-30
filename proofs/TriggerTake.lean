import TriggerSelection

open Aeneas Aeneas.Std mtg_engine

namespace TriggerTake
/-- During ordered removal the prefix has shifted left and the suffix remains
    unchanged. The final duplicate is truncated only after this loop finishes. -/
def Shifted (original : List triggers.Captured) (start : Nat)
    (pile : alloc.vec.Vec triggers.Captured) (i : Usize) : Prop :=
  pile.val.length = original.length ∧ start ≤ i.val ∧ i.val < original.length ∧
  (∀ j, j < i.val → pile.val[j]? = (original.eraseIdx start)[j]?) ∧
  (∀ j, i.val ≤ j → pile.val[j]? = original[j]?)

@[step] theorem remove_loop_spec (original : List triggers.Captured) (start : Nat)
    (pile : alloc.vec.Vec triggers.Captured) (i : Usize)
    (hlen : original.length ≤ Usize.max) (hinv : Shifted original start pile i) :
    triggers.Batch.take_loop pile i ⦃ p => p.val.length = original.length ∧
      p.val.take (original.length - 1) = original.eraseIdx start ⦄ := by
  unfold triggers.Batch.take_loop
  apply loop.spec_decr_nat
    (fun x => original.length - x.2.val)
    (fun x => Shifted original start x.1 x.2)
  · rintro ⟨p, k⟩ h
    rcases h with ⟨hl, hs, hk, hpre, hpost⟩
    dsimp only at hl hs hk hpre hpost
    unfold triggers.Batch.take_loop.body
    step as ⟨k1, hk1⟩
    by_cases hc : k1 < alloc.vec.Vec.len p
    · simp only [hc, ↓reduceIte]
      step
      step
      rw [index_mut_back_post]
      constructor
      · refine ⟨?_, by omega, by scalar_tac, ?_, ?_⟩
        · simp [alloc.vec.Vec.set_val_eq, hl]
        · intro j hj
          simp only [alloc.vec.Vec.set_val_eq]
          by_cases he : j = k.val
          · subst j
            rw [List.getElem?_set_self (by scalar_tac),
              List.getElem?_eraseIdx_of_ge hs, ← hk1, ← hpost k1.val (by omega)]
            simp [c_post]
          · rw [List.getElem?_set_ne (by omega)]
            exact hpre j (by omega)
        · intro j hj
          simp only [alloc.vec.Vec.set_val_eq]
          rw [List.getElem?_set_ne (by omega)]
          exact hpost j (by omega)
      · omega
    · simp only [hc, ↓reduceIte, WP.spec_ok]
      refine ⟨hl, ?_⟩
      have kend : k.val = original.length - 1 := by scalar_tac
      apply List.ext_getElem?
      intro j
      by_cases hj : j < original.length - 1
      · rw [List.getElem?_take_of_lt hj]
        exact hpre j (by omega)
      · rw [List.getElem?_eq_none (by simp; omega),
          List.getElem?_eq_none (by rw [List.length_eraseIdx_of_lt (by omega)]; omega)]
  · exact hinv


@[step] theorem selected (batch : triggers.Batch) (player : Player) (index : Usize)
    (owner : triggers.Batch.actor batch = .ok (some player))
    (inside : index.val < batch.pending.length)
    (controller : batch.pending.val[index.val].source.controller = player) :
    triggers.Batch.take batch player index ⦃ r =>
      r.1 = some batch.pending.val[index.val] ∧
      r.2.active = batch.active ∧
      r.2.pending.val = batch.pending.val.eraseIdx index.val ⦄ := by
  have hinv : Shifted batch.pending.val index.val batch.pending index := by
    refine ⟨rfl, le_refl _, inside, ?_, ?_⟩
    · intro j hj; exact (List.getElem?_eraseIdx_of_lt hj).symm
    · intros; rfl
  have in_range : ¬index ≥ alloc.vec.Vec.len batch.pending := by scalar_tac
  unfold triggers.Batch.take
  rw [owner]
  cases hp : player <;>
    simp [Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant, in_range]
  all_goals
    step as ⟨entry, lookup⟩
    have he : entry.source.controller = player := by simpa [lookup] using controller
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      he, hp, Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]
    simp
    step with remove_loop_spec batch.pending.val index.val batch.pending index batch.pending.property hinv as ⟨shifted, same_length, shifted_prefix⟩
    step as ⟨length, len_eq⟩
    step as ⟨resized, resize_eq⟩
    · rfl
    · refine ⟨by simpa using lookup, ?_⟩
      have heq : length.val = batch.pending.val.length - 1 := by scalar_tac
      rw [resize_eq]
      simpa [List.resize, heq, same_length] using shifted_prefix

#print axioms selected
end TriggerTake
