import InteractionCardCastMenu

open Aeneas Aeneas.Std mtg_engine

namespace InteractionCastTiming
open InteractionCardCastMenu

noncomputable def eligible (card : cards.Card) (sorcery : Bool) : Bool :=
  match (Mana.facts card).card_type with
  | .BasicLand => false
  | .Instant => true
  | _ => sorcery

/-- Compositional specification of the conditional inside the extracted
    hand loop. The enclosing loop must still establish its card/index bounds. -/
theorem dispatch_spec (actions : alloc.vec.Vec Action) (pool : interaction.ManaPool)
    (card : cards.Card) (hand : Usize) (targets : Slice Target) (sorcery : Bool)
    (hc : card.val < 46) (ht : targets.length ≤ 82)
    (hcap : actions.length + 435584 < Usize.max) :
    (do
      let b ← cards.Card.is_land card
      if b then Result.ok actions
      else if sorcery then add_card_casts actions pool card hand targets
      else do
        let f ← cards.Card.facts card
        let b1 ← registry.CardType.Insts.CoreCmpPartialEqCardType.eq f.card_type .Instant
        if b1 then add_card_casts actions pool card hand targets else Result.ok actions) ⦃ r =>
      r.length ≤ actions.length + 435584 ∧ ∀ action,
        action ∈ r.val ↔ action ∈ actions.val ∨
          eligible card sorcery = true ∧ LegalCardAction pool card hand targets.val action ⦄ := by
  unfold cards.Card.is_land
  rw [InteractionCasting.catalog_facts card (by omega)]
  simp only [bind_ok]
  cases htcard : (Mana.facts card).card_type <;> cases sorcery <;>
    simp [eligible, htcard, registry.CardType.Insts.CoreCmpPartialEqCardType.eq,
      registry.CardType.read_discriminant, bind_ok]
  all_goals exact card_casts_membership actions pool card hand targets (by omega) ht hcap

end InteractionCastTiming
