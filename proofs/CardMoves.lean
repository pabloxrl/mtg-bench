import Opening

open Aeneas Aeneas.Std mtg_engine

namespace CardMoves
/-- During ordered removal the prefix has shifted left and the suffix remains
    unchanged. The final duplicate is truncated only after this loop finishes. -/
def Shifted (original : List cards.Card) (start : Nat)
    (pile : alloc.vec.Vec cards.Card) (i : Usize) : Prop :=
  pile.val.length = original.length ∧ start ≤ i.val ∧ i.val < original.length ∧
  (∀ j, j < i.val → pile.val[j]? = (original.eraseIdx start)[j]?) ∧
  (∀ j, i.val ≤ j → pile.val[j]? = original[j]?)

@[step] theorem remove_loop_spec (original : List cards.Card) (start : Nat)
    (pile : alloc.vec.Vec cards.Card) (i : Usize)
    (hlen : original.length ≤ 40) (hinv : Shifted original start pile i) :
    remove_card_loop pile i ⦃ p => p.val.length = original.length ∧
      p.val.take (original.length - 1) = original.eraseIdx start ⦄ := by
  unfold remove_card_loop
  apply loop.spec_decr_nat
    (fun x => original.length - x.2.val)
    (fun x => Shifted original start x.1 x.2)
  · rintro ⟨p, k⟩ h
    rcases h with ⟨hl, hs, hk, hpre, hpost⟩
    dsimp only at hl hs hk hpre hpost
    unfold remove_card_loop.body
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

@[step] theorem remove_spec (pile : alloc.vec.Vec cards.Card) (index : Usize)
    (hi : index.val < pile.length) (hlen : pile.length ≤ 40) :
    remove_card pile index ⦃ r =>
      r.1 = pile.val[index.val]! ∧ r.2.val = pile.val.eraseIdx index.val ⦄ := by
  have hinv : Shifted pile.val index.val pile index := by
    refine ⟨rfl, le_refl _, hi, ?_, ?_⟩
    · intro j hj; exact (List.getElem?_eraseIdx_of_lt hj).symm
    · intros; rfl
  unfold remove_card
  step
  step with remove_loop_spec pile.val index.val
  step
  step
  · rfl
  · have hlt : index.val < pile.val.length := hi
    refine ⟨by simpa [hlt] using card_post, ?_⟩
    have heq : i1.val = pile.val.length - 1 := by scalar_tac
    have hle : i1.val ≤ pile1.val.length := by scalar_tac
    rw [pile2_post]
    simpa [List.resize, heq, pile1_post] using pile1_post1

end CardMoves
