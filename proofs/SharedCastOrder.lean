import InteractionPaymentOrder
import SharedCastTiming

open Aeneas Aeneas.Std mtg_engine

namespace SharedCastOrder
open InteractionMana InteractionPaymentExact InteractionPaidCastMenu SharedCastChoices SharedCardCastMenu

noncomputable def choices (pool : interaction.ManaPool) (card : cards.Card)
    (hand : Usize) (targets : List Target) : List Action :=
  cardChoices (Mana.facts card).ability hand targets
    ((InteractionPaymentOrder.payments (amounts pool) (Mana.facts card).cost).map InteractionPaymentOrder.decode)

/-- Actual per-card menus preserve payment order and each payment's target order. -/
@[step] theorem card_order (actions : alloc.vec.Vec Action)
    (pool : interaction.ManaPool) (card : cards.Card) (hand : Usize) (targets : Slice Target)
    (hc : card.val < 60) (ht : targets.length ≤ 482)
    (hcap : actions.length + 14899584 < Usize.max) :
    add_card_casts actions pool card hand targets ⦃ r =>
      r.length ≤ actions.length + 14899584 ∧ r.val = actions.val ++ choices pool card hand targets.val ⦄ := by
  have hg := catalog_generic_bound card (by omega)
  unfold add_card_casts
  rw [Mana.expanded_facts_refines card (by omega)]
  simp only [bind_ok]
  cases hab : (Mana.facts card).ability with
  | Spell program =>
    have bound := catalog_program_bound card hc program hab
    cases htarg : program.targets with
    | None =>
      simp only [htarg,bind_ok]
      change add_paid_casts actions pool (Mana.facts card).cost hand ⦃ r => _ ⦄
      unfold add_paid_casts
      step with WP.spec_and (payments_exact pool (Mana.facts card).cost hg)
        (InteractionPaymentOrder.payments_exact_order pool (Mana.facts card).cost hg)
        as ⟨payments, hbound, _, order⟩
      step with append_casts actions hand payments (by scalar_tac) as ⟨result, hresult⟩
      refine ⟨?_, ?_⟩
      · change result.val.length ≤ actions.val.length + 14899584
        rw [hresult,List.length_append,List.length_map]
        change payments.val.length ≤ 117649 at hbound
        omega
      · simpa only [choices,hab,cardChoices,htarg,order] using hresult
    | One filter =>
      simp only [htarg,bind_ok]
      change (do
        let payments ← interaction.payments pool (Mana.facts card).cost
        add_card_casts_loop0 actions hand targets (.One filter) payments 0#usize) ⦃ r => _ ⦄
      step with WP.spec_and (InteractionPaymentOrder.payments_exact_order pool (Mana.facts card).cost hg)
        (SpellPayments.payments_total pool (Mana.facts card).cost bound.1)
        as ⟨payments, order, hsmall, _⟩
      step with SharedProgramCastChoices.append_single actions hand targets (.One filter) payments rfl ht
        (by scalar_tac) as ⟨result,hresult⟩
      refine ⟨?_,?_⟩
      · change result.val.length ≤ actions.val.length + 14899584
        rw [hresult,List.length_append,SharedProgramCastChoices.single_casts_length]
        have hb := Nat.mul_le_mul hsmall ht
        change payments.val.length * targets.val.length ≤ 4096 * 482 at hb
        omega
      · simpa only [choices,hab,cardChoices,htarg,SharedProgramCastChoices.two,order] using hresult
    | TwoDistinct first second => simp [htarg,SharedProgramCastChoices.two] at bound
  | Damage first second =>
    have hgsmall : (Mana.facts card).cost.generic.val ≤ 1 := by
      simpa only [hab] using catalog_damage_generic_bound card (by omega)
    step with WP.spec_and (InteractionPaymentOrder.payments_exact_order pool (Mana.facts card).cost hg)
      (InteractionPaymentSmall.payments_total pool (Mana.facts card).cost hgsmall)
      as ⟨payments, order, hsmall, _⟩
    step with append_targeted_casts actions hand targets second payments ht
      (by scalar_tac) as ⟨result, hresult⟩
    refine ⟨?_, ?_⟩
    · change result.val.length ≤ actions.val.length + 14899584
      rw [hresult, List.length_append]
      have hb := casts_bound hand (second != 0#u16) targets.val payments.val ht
      change payments.val.length ≤ 64 at hsmall
      omega
    · simpa only [choices, hab, cardChoices, order] using hresult
  | Vanilla | PreventDamage _ _ | Triggered _ | Activated _ | Keywords _ | BasicMana _ | GraveyardTrample _ =>
    unfold add_paid_casts
    step with WP.spec_and (payments_exact pool (Mana.facts card).cost hg)
      (InteractionPaymentOrder.payments_exact_order pool (Mana.facts card).cost hg)
      as ⟨payments, hbound, _, order⟩
    step with append_casts actions hand payments (by scalar_tac) as ⟨result, hresult⟩
    refine ⟨?_, ?_⟩
    · change result.val.length ≤ actions.val.length + 14899584
      rw [hresult, List.length_append, List.length_map]
      change payments.val.length ≤ 117649 at hbound
      omega
    · simpa only [choices, hab, cardChoices, order] using hresult


theorem dispatch_order (actions : alloc.vec.Vec Action) (pool : interaction.ManaPool)
    (card : cards.Card) (hand : Usize) (targets : Slice Target) (sorcery : Bool)
    (hc : card.val < 60) (ht : targets.length ≤ 482)
    (hcap : actions.length + 14899584 < Usize.max) :
    (do
      let b ← cards.Card.is_land card
      if b then Result.ok actions
      else if sorcery then add_card_casts actions pool card hand targets
      else do
        let f ← cards.Card.facts card
        let b1 ← registry.CardType.Insts.CoreCmpPartialEqCardType.eq f.card_type .Instant
        if b1 then add_card_casts actions pool card hand targets else Result.ok actions) ⦃ r =>
      r.length ≤ actions.length + 14899584 ∧
        r.val = actions.val ++ (if SharedCastTiming.eligible card sorcery then choices pool card hand targets.val else []) ⦄ := by
  unfold cards.Card.is_land
  rw [Mana.expanded_facts_refines card (by omega)]
  simp only [bind_ok]
  cases htcard : (Mana.facts card).card_type <;> cases sorcery <;>
    simp [SharedCastTiming.eligible, htcard, registry.CardType.Insts.CoreCmpPartialEqCardType.eq,
      registry.CardType.read_discriminant, bind_ok]
  all_goals exact card_order actions pool card hand targets (by omega) ht hcap

end SharedCastOrder
