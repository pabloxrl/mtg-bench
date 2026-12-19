import InteractionSpellCastMenu
import InteractionPaymentSmall

open Aeneas Aeneas.Std mtg_engine

namespace InteractionCardCastMenu
open InteractionMana InteractionPaymentSoundness InteractionPaymentExact InteractionPaidCastMenu InteractionSpellCastMenu

/-- Bounds are checked over the actual extracted catalog, including internal
    response fixtures; they are not inferred from Oracle prose. -/
theorem catalog_generic_bound (card : cards.Card) (hc : card.val < 37) :
    (Mana.facts card).cost.generic.val ≤ 6 := by
  have all : ∀ i : Fin 37,
      (Mana.facts (Usize.ofNat i.val (by scalar_tac))).cost.generic.val ≤ 6 := by
    intro i
    fin_cases i <;> simp [Mana.facts, cards.CATALOG]
  exact all ⟨card.val, hc⟩

theorem catalog_damage_generic_bound (card : cards.Card) (hc : card.val < 37) :
    match (Mana.facts card).ability with
    | .Damage _ _ => (Mana.facts card).cost.generic.val ≤ 1
    | _ => True := by
  have all : ∀ i : Fin 37,
      match (Mana.facts (Usize.ofNat i.val (by scalar_tac))).ability with
      | .Damage _ _ => (Mana.facts (Usize.ofNat i.val (by scalar_tac))).cost.generic.val ≤ 1
      | _ => True := by
    intro i
    fin_cases i <;> simp [Mana.facts, cards.CATALOG]
  exact all ⟨card.val, hc⟩

def cardChoices (ability : registry.Ability) (hand : Usize) (targets : List Target)
    (payments : List interaction.ManaPool) : List Action :=
  match ability with
  | .Damage _ second => casts hand (second != 0#u16) targets payments
  | _ => payments.map (Action.CastPaid hand)

@[step] theorem card_casts_refines (actions : alloc.vec.Vec Action)
    (pool : interaction.ManaPool) (card : cards.Card) (hand : Usize) (targets : Slice Target)
    (hc : card.val < 37) (ht : targets.length ≤ 82)
    (hcap : actions.length + 435584 < Usize.max) :
    add_card_casts actions pool card hand targets ⦃ r =>
      r.length ≤ actions.length + 435584 ∧ ∃ payments : List interaction.ManaPool,
        r.val = actions.val ++ cardChoices (Mana.facts card).ability hand targets.val payments ∧
        payments.length ≤ 117649 ∧ ∀ payment, payment ∈ payments ↔ Payable (Mana.facts card).cost pool payment ⦄ := by
  have hg := catalog_generic_bound card hc
  unfold add_card_casts
  rw [InteractionCasting.catalog_facts card hc]
  simp only [bind_ok]
  cases hab : (Mana.facts card).ability with
  | Damage first second =>
    simp only [cardChoices]
    have hgsmall : (Mana.facts card).cost.generic.val ≤ 1 := by
      simpa only [hab] using catalog_damage_generic_bound card hc
    step with WP.spec_and (payments_exact pool (Mana.facts card).cost hg)
      (InteractionPaymentSmall.payments_total pool (Mana.facts card).cost hgsmall)
      as ⟨payments, hbound, hsound, hsmall, _⟩
    step with append_targeted_casts actions hand targets second payments ht
      (by scalar_tac) as ⟨result, hresult⟩
    refine ⟨?_, payments.val, hresult, hbound, hsound⟩
    change result.val.length ≤ actions.val.length + 435584
    rw [hresult, List.length_append]
    have hb := casts_bound hand (second != 0#u16) targets.val payments.val ht
    change payments.val.length ≤ 64 at hsmall
    omega
  | Vanilla | Keywords _ | BasicMana _ | GraveyardTrample _ =>
    simp only [cardChoices]
    apply WP.spec_mono (paid_casts_refines actions pool (Mana.facts card).cost hand hg (by scalar_tac))
    intro r hr
    obtain ⟨payments, he, hb, hp⟩ := hr
    refine ⟨?_, payments, he, hb, hp⟩
    change r.val.length ≤ actions.val.length + 435584
    rw [he, List.length_append, List.length_map]
    omega

theorem card_choices_membership (ability : registry.Ability) (hand : Usize)
    (targets : List Target) (payments : List interaction.ManaPool) (action : Action) :
    action ∈ cardChoices ability hand targets payments ↔
      ∃ payment ∈ payments, action ∈ cardChoices ability hand targets [payment] := by
  cases ability <;> simp [cardChoices, casts, eq_comm]

def LegalCardAction (pool : interaction.ManaPool) (card : cards.Card) (hand : Usize)
    (targets : List Target) (action : Action) : Prop :=
  ∃ payment, Payable (Mana.facts card).cost pool payment ∧
    action ∈ cardChoices (Mana.facts card).ability hand targets [payment]

@[step] theorem card_casts_membership (actions : alloc.vec.Vec Action)
    (pool : interaction.ManaPool) (card : cards.Card) (hand : Usize) (targets : Slice Target)
    (hc : card.val < 37) (ht : targets.length ≤ 82)
    (hcap : actions.length + 435584 < Usize.max) :
    add_card_casts actions pool card hand targets ⦃ r =>
      r.length ≤ actions.length + 435584 ∧ ∀ action,
        action ∈ r.val ↔ action ∈ actions.val ∨ LegalCardAction pool card hand targets.val action ⦄ := by
  apply WP.spec_mono (card_casts_refines actions pool card hand targets hc ht hcap)
  intro r hr
  obtain ⟨hb, payments, he, _, hmember⟩ := hr
  refine ⟨hb, ?_⟩
  intro action
  rw [he, List.mem_append, card_choices_membership]
  simp only [LegalCardAction, hmember]

end InteractionCardCastMenu
