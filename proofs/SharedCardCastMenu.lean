import SharedCastChoices
import InteractionPaymentSmall
import InteractionResolver
import SharedProgramCastChoices
import SpellPayments

open Aeneas Aeneas.Std mtg_engine

namespace SharedCardCastMenu
open InteractionMana InteractionPaymentSoundness InteractionPaymentExact InteractionPaidCastMenu SharedCastChoices

/-- Bounds are checked over the actual extracted catalog, including internal
    response fixtures; they are not inferred from Oracle prose. -/
theorem catalog_generic_bound (card : cards.Card) (hc : card.val < 60) :
    (Mana.facts card).cost.generic.val ≤ 6 := by
  have all : ∀ i : Fin 60, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f → f.cost.generic.val ≤ 6 := by
    intro i f hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst f <;> simp
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.expanded_facts_refines card (by omega))

theorem catalog_damage_generic_bound (card : cards.Card) (hc : card.val < 60) :
    match (Mana.facts card).ability with
    | .Damage _ _ => (Mana.facts card).cost.generic.val ≤ 1
    | _ => True := by
  have all : ∀ i : Fin 60, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
      match f.ability with
      | .Damage _ _ => f.cost.generic.val ≤ 1
      | _ => True := by
    intro i f hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst f <;> simp
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.expanded_facts_refines card (by omega))

/-- The selected catalog uses at most three generic mana and no double-target
    typed programs. This is checked against every actual extracted definition. -/
theorem catalog_program_bound (card : cards.Card) (hc : card.val < 60) :
    ∀ program, (Mana.facts card).ability = .Spell program →
      (Mana.facts card).cost.generic.val ≤ 3 ∧ SharedProgramCastChoices.two program.targets = false := by
  have all : ∀ i : Fin 60, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
      ∀ program, f.ability = .Spell program →
        f.cost.generic.val ≤ 3 ∧ SharedProgramCastChoices.two program.targets = false := by
    intro i f hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst f <;> simp [SharedProgramCastChoices.two]
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.expanded_facts_refines card hc)

def cardChoices (ability : registry.Ability) (hand : Usize) (targets : List Target)
    (payments : List interaction.ManaPool) : List Action :=
  match ability with
  | .Damage _ second => casts hand (second != 0#u16) targets payments
  | .Spell program => match program.targets with
    | .None => payments.map (Action.CastPaid hand)
    | choice => casts hand (SharedProgramCastChoices.two choice) targets payments
  | _ => payments.map (Action.CastPaid hand)

@[step] theorem card_casts_refines (actions : alloc.vec.Vec Action)
    (pool : interaction.ManaPool) (card : cards.Card) (hand : Usize) (targets : Slice Target)
    (hc : card.val < 60) (ht : targets.length ≤ 482)
    (hcap : actions.length + 14899584 < Usize.max) :
    add_card_casts actions pool card hand targets ⦃ r =>
      r.length ≤ actions.length + 14899584 ∧ ∃ payments : List interaction.ManaPool,
        r.val = actions.val ++ cardChoices (Mana.facts card).ability hand targets.val payments ∧
        payments.length ≤ 117649 ∧ ∀ payment, payment ∈ payments ↔ Payable (Mana.facts card).cost pool payment ⦄ := by
  have hg := catalog_generic_bound card hc
  unfold add_card_casts
  rw [Mana.expanded_facts_refines card (by omega)]
  simp only [bind_ok]
  cases hab : (Mana.facts card).ability with
  | Spell program =>
    have bound := catalog_program_bound card hc program hab
    cases htarg : program.targets with
    | None =>
      simp only [htarg,bind_ok,cardChoices,Bool.false_eq_true,↓reduceIte,SharedProgramCastChoices.two]
      apply WP.spec_mono (paid_casts_refines actions pool (Mana.facts card).cost hand hg (by scalar_tac))
      intro r hr
      obtain ⟨payments, he, hb, hp⟩ := hr
      refine ⟨?_, payments, he, hb, hp⟩
      change r.val.length ≤ actions.val.length + 14899584
      rw [he,List.length_append,List.length_map]
      omega
    | One filter =>
      simp only [htarg,bind_ok,cardChoices,Bool.false_eq_true,↓reduceIte,SharedProgramCastChoices.two]
      change (do
        let payments ← interaction.payments pool (Mana.facts card).cost
        add_card_casts_loop0 actions hand targets (.One filter) payments 0#usize) ⦃ r => _ ⦄
      step with WP.spec_and (payments_exact pool (Mana.facts card).cost hg)
        (SpellPayments.payments_total pool (Mana.facts card).cost bound.1)
        as ⟨payments, hbound, hsound, hsmall, _⟩
      step with SharedProgramCastChoices.append_single actions hand targets (.One filter) payments rfl ht
        (by scalar_tac) as ⟨result, hresult⟩
      refine ⟨?_, payments.val, hresult, hbound, hsound⟩
      change result.val.length ≤ actions.val.length + 14899584
      rw [hresult,List.length_append,SharedProgramCastChoices.single_casts_length]
      have hb := Nat.mul_le_mul hsmall ht
      change payments.val.length * targets.val.length ≤ 4096 * 482 at hb
      omega
    | TwoDistinct first second =>
      simp [htarg,SharedProgramCastChoices.two] at bound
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
    change result.val.length ≤ actions.val.length + 14899584
    rw [hresult, List.length_append]
    have hb := casts_bound hand (second != 0#u16) targets.val payments.val ht
    change payments.val.length ≤ 64 at hsmall
    omega
  | Vanilla | PreventDamage _ _ | Triggered _ | Activated _ | Keywords _ | BasicMana _ | GraveyardTrample _ =>
    simp only [cardChoices]
    apply WP.spec_mono (paid_casts_refines actions pool (Mana.facts card).cost hand hg (by scalar_tac))
    intro r hr
    obtain ⟨payments, he, hb, hp⟩ := hr
    refine ⟨?_, payments, he, hb, hp⟩
    change r.val.length ≤ actions.val.length + 14899584
    rw [he, List.length_append, List.length_map]
    omega

theorem card_choices_membership (ability : registry.Ability) (hand : Usize)
    (targets : List Target) (payments : List interaction.ManaPool) (action : Action) :
    action ∈ cardChoices ability hand targets payments ↔
      ∃ payment ∈ payments, action ∈ cardChoices ability hand targets [payment] := by
  cases ability <;> simp [cardChoices, casts, eq_comm]
  case Spell program => cases program.targets <;> simp [casts,eq_comm]

def LegalCardAction (pool : interaction.ManaPool) (card : cards.Card) (hand : Usize)
    (targets : List Target) (action : Action) : Prop :=
  ∃ payment, Payable (Mana.facts card).cost pool payment ∧
    action ∈ cardChoices (Mana.facts card).ability hand targets [payment]

@[step] theorem card_casts_membership (actions : alloc.vec.Vec Action)
    (pool : interaction.ManaPool) (card : cards.Card) (hand : Usize) (targets : Slice Target)
    (hc : card.val < 60) (ht : targets.length ≤ 482)
    (hcap : actions.length + 14899584 < Usize.max) :
    add_card_casts actions pool card hand targets ⦃ r =>
      r.length ≤ actions.length + 14899584 ∧ ∀ action,
        action ∈ r.val ↔ action ∈ actions.val ∨ LegalCardAction pool card hand targets.val action ⦄ := by
  apply WP.spec_mono (card_casts_refines actions pool card hand targets hc ht hcap)
  intro r hr
  obtain ⟨hb, payments, he, _, hmember⟩ := hr
  refine ⟨hb, ?_⟩
  intro action
  rw [he, List.mem_append, card_choices_membership]
  simp only [LegalCardAction, hmember]

#print axioms card_casts_refines
end SharedCardCastMenu
