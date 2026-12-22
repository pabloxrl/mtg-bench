import ActivatedPayments
import ActivatedExecution

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedRepresentation

/-- Compiler-duplicated source searches and timing branches retain exactly the
    same implementation. Each equality is checked on generated definitions. -/
theorem source_body : Game.apply_loop3.body = Game.apply_loop2.body := rfl

theorem payment_body : activated.Game.add_activation_actions_loop0_loop1.body =
    activated.Game.add_activation_actions_loop0_loop0.body := rfl

theorem targets_loop : activated.Game.add_activation_actions_loop0_loop1_loop0 =
    activated.Game.add_activation_actions_loop0_loop0_loop0 := rfl

theorem targets_body : activated.Game.add_activation_actions_loop0_loop1_loop0.body =
    activated.Game.add_activation_actions_loop0_loop0_loop0.body := rfl

/-- The selected catalog determines the exact mana kind; no arbitrary-card
    validity premise is supplied by the caller. -/
theorem kind (card : Fin 52) :
    mana_kind (Usize.ofNat card.val (by scalar_tac)) =
      .ok (InteractionManaMenu.kind (Usize.ofNat card.val (by scalar_tac))) :=
  InteractionManaMenu.kind_catalog_refines _ card.isLt

end ActivatedRepresentation
