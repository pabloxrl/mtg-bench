import InteractionCastOrder
import InteractionHandCastMenu

open Aeneas Aeneas.Std mtg_engine

namespace InteractionHandOrder
open InteractionCastOrder InteractionCastTiming OpeningActions

noncomputable def choice (cards : List cards.Card) (pool : interaction.ManaPool)
    (sorcery : Bool) (targets : List Target) (i : Nat) : List Action :=
  match cards[i]? with
  | none => []
  | some card => if eligible card sorcery then choices pool card (index i) targets else []

noncomputable def menu (cards : List cards.Card) (pool : interaction.ManaPool)
    (sorcery : Bool) (targets : List Target) (count : Nat) : List Action :=
  (List.range count).flatMap (choice cards pool sorcery targets)

theorem menu_step (cards : List cards.Card) (pool : interaction.ManaPool)
    (sorcery : Bool) (targets : List Target) (i : Usize) (hi : i.val < cards.length) :
    menu cards pool sorcery targets (i.val + 1) = menu cards pool sorcery targets i.val ++
      (if eligible cards[i.val] sorcery then choices pool cards[i.val] i targets else []) := by
  simp [menu, List.range_succ, choice, List.getElem?_eq_getElem hi]

@[step] theorem hand_order (hand : Slice cards.Card) (pool : interaction.ManaPool)
    (sorcery : Bool) (targets : Slice Target) (actions : alloc.vec.Vec Action)
    (hh : hand.length ≤ 40) (hc : ∀ c ∈ hand.val, c.val < 52)
    (ht : targets.length ≤ 82)
    (hcap : actions.length + 40 * 435584 < Usize.max) :
    add_hand_casts hand pool sorcery targets actions ⦃ r =>
      r.length ≤ actions.length + hand.length * 435584 ∧
      r.val = actions.val ++ menu hand.val pool sorcery targets.val hand.length ⦄ := by
  unfold add_hand_casts add_hand_casts_loop
  apply loop.spec_decr_nat
    (fun x => hand.length - x.2.val)
    (fun x => x.2.val ≤ hand.length ∧ x.1.length ≤ actions.length + x.2.val * 435584 ∧
      x.1.val = actions.val ++ menu hand.val pool sorcery targets.val x.2.val)
  · rintro ⟨cur, i⟩ ⟨hi, hb, order⟩
    dsimp only at hi hb order
    unfold add_hand_casts_loop.body
    by_cases hlt : i < Slice.len hand
    · have hidx : i.val < hand.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨card, hcard⟩
      have hcvalid : card.val < 52 := hc card (by rw [hcard]; exact List.getElem_mem _)
      have hd := dispatch_order cur pool card i targets sorcery hcvalid ht (by scalar_tac)
      unfold cards.Card.is_land at hd ⊢
      rw [InteractionCasting.catalog_facts card (by omega)] at hd ⊢
      simp only [bind_ok] at hd ⊢
      cases htype : (Mana.facts card).card_type <;> simp only [htype, bind_ok] at hd ⊢
      all_goals
        step with hd as ⟨next, hn, horder⟩
        step as ⟨nextIndex, hnext⟩
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [hnext]
          omega
        · rw [hnext, menu_step hand.val pool sorcery targets.val i hidx, horder, order]
          simp only [hcard, List.append_assoc]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = hand.length := by scalar_tac
      exact ⟨by simpa [hend] using hb, by simpa [hend] using order⟩
  · simp [menu]

end InteractionHandOrder
