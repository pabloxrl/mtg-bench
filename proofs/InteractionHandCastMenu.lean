import InteractionCastTiming

open Aeneas Aeneas.Std mtg_engine

namespace InteractionHandCastMenu
open InteractionCardCastMenu InteractionCastTiming

def HandAction (cards : List cards.Card) (pool : interaction.ManaPool) (sorcery : Bool)
    (targets : List Target) (count : Nat) (action : Action) : Prop :=
  ∃ i : Usize, i.val < count ∧ i.val < cards.length ∧
    eligible cards[i.val]! sorcery = true ∧ LegalCardAction pool cards[i.val]! i targets action

theorem hand_step (cards : List cards.Card) (pool : interaction.ManaPool) (sorcery : Bool)
    (targets : List Target) (i : Usize) (hi : i.val < cards.length) (action : Action) :
    HandAction cards pool sorcery targets (i.val + 1) action ↔
      HandAction cards pool sorcery targets i.val action ∨
        eligible cards[i.val]! sorcery = true ∧ LegalCardAction pool cards[i.val]! i targets action := by
  constructor
  · rintro ⟨j, hj, hjc, he, hl⟩
    by_cases hlt : j.val < i.val
    · exact Or.inl ⟨j, hlt, hjc, he, hl⟩
    · have hji : j = i := UScalar.eq_of_val_eq (by omega)
      subst j
      exact Or.inr ⟨he, hl⟩
  · intro h
    rcases h with ⟨j, hj, hjc, he, hl⟩ | ⟨he, hl⟩
    · exact ⟨j, by omega, hjc, he, hl⟩
    · exact ⟨i, by omega, hi, he, hl⟩

@[step] theorem hand_casts_refines (hand : Slice cards.Card) (pool : interaction.ManaPool)
    (sorcery : Bool) (targets : Slice Target) (actions : alloc.vec.Vec Action)
    (hh : hand.length ≤ 40) (hc : ∀ c ∈ hand.val, c.val < 46)
    (ht : targets.length ≤ 82)
    (hcap : actions.length + 40 * 435584 < Usize.max) :
    add_hand_casts hand pool sorcery targets actions ⦃ r =>
      r.length ≤ actions.length + hand.length * 435584 ∧ ∀ action,
        action ∈ r.val ↔ action ∈ actions.val ∨
          HandAction hand.val pool sorcery targets.val hand.length action ⦄ := by
  unfold add_hand_casts add_hand_casts_loop
  apply loop.spec_decr_nat
    (fun x => hand.length - x.2.val)
    (fun x => x.2.val ≤ hand.length ∧ x.1.length ≤ actions.length + x.2.val * 435584 ∧
      ∀ action, action ∈ x.1.val ↔ action ∈ actions.val ∨
        HandAction hand.val pool sorcery targets.val x.2.val action)
  · rintro ⟨cur, i⟩ ⟨hi, hb, hm⟩
    dsimp only at hi hb hm
    unfold add_hand_casts_loop.body
    by_cases hlt : i < Slice.len hand
    · have hidx : i.val < hand.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨card, hcard⟩
      have hcvalid : card.val < 46 := hc card (by rw [hcard]; exact List.getElem_mem _)
      have hd := dispatch_spec cur pool card i targets sorcery hcvalid ht (by scalar_tac)
      unfold cards.Card.is_land at hd ⊢
      rw [InteractionCasting.catalog_facts card (by omega)] at hd ⊢
      simp only [bind_ok] at hd ⊢
      cases htype : (Mana.facts card).card_type <;> simp only [htype, bind_ok] at hd ⊢
      all_goals
        step with hd as ⟨next, hn, hmember⟩
        step as ⟨nextIndex, hnext⟩
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [hnext]
          omega
        · intro action
          rw [hmember, hm, hnext, hand_step hand.val pool sorcery targets.val i hidx action]
          have hcard' : card = hand.val[i.val]! := by simpa only [_root_.getElem!_pos hand.val i.val hidx] using hcard
          simp only [hcard', or_assoc]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = hand.length := by scalar_tac
      exact ⟨by simpa [hend] using hb, by simpa [hend] using hm⟩
  · simp [HandAction]

end InteractionHandCastMenu
