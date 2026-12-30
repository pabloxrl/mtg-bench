import generated.MtgEngine

/- The executable registry uses separate generated data constants to keep the
   extracted array literal small. Unfold those checked constants in catalog
   refinements; no rule, equation or lookup is assumed here. -/
attribute [simp] mtg_engine.cards.DEFINITION_0 mtg_engine.cards.DEFINITION_1 mtg_engine.cards.DEFINITION_2 mtg_engine.cards.DEFINITION_3 mtg_engine.cards.DEFINITION_4 mtg_engine.cards.DEFINITION_5 mtg_engine.cards.DEFINITION_6 mtg_engine.cards.DEFINITION_7 mtg_engine.cards.DEFINITION_8 mtg_engine.cards.DEFINITION_9 mtg_engine.cards.DEFINITION_10 mtg_engine.cards.DEFINITION_11 mtg_engine.cards.DEFINITION_12 mtg_engine.cards.DEFINITION_13 mtg_engine.cards.DEFINITION_14 mtg_engine.cards.DEFINITION_15 mtg_engine.cards.DEFINITION_16 mtg_engine.cards.DEFINITION_17 mtg_engine.cards.DEFINITION_18 mtg_engine.cards.DEFINITION_19 mtg_engine.cards.DEFINITION_20 mtg_engine.cards.DEFINITION_21 mtg_engine.cards.DEFINITION_22 mtg_engine.cards.DEFINITION_23 mtg_engine.cards.DEFINITION_24 mtg_engine.cards.DEFINITION_25 mtg_engine.cards.DEFINITION_26 mtg_engine.cards.DEFINITION_27 mtg_engine.cards.DEFINITION_28 mtg_engine.cards.DEFINITION_29 mtg_engine.cards.DEFINITION_30 mtg_engine.cards.DEFINITION_31 mtg_engine.cards.DEFINITION_32 mtg_engine.cards.DEFINITION_33 mtg_engine.cards.DEFINITION_34 mtg_engine.cards.DEFINITION_35 mtg_engine.cards.DEFINITION_36 mtg_engine.cards.DEFINITION_37 mtg_engine.cards.DEFINITION_38 mtg_engine.cards.DEFINITION_39 mtg_engine.cards.DEFINITION_40 mtg_engine.cards.DEFINITION_41 mtg_engine.cards.DEFINITION_42 mtg_engine.cards.DEFINITION_43 mtg_engine.cards.DEFINITION_44 mtg_engine.cards.DEFINITION_45 mtg_engine.cards.DEFINITION_46 mtg_engine.cards.DEFINITION_47 mtg_engine.cards.DEFINITION_48 mtg_engine.cards.DEFINITION_49 mtg_engine.cards.DEFINITION_50 mtg_engine.cards.DEFINITION_51 mtg_engine.cards.DEFINITION_52 mtg_engine.cards.DEFINITION_53 mtg_engine.cards.DEFINITION_54 mtg_engine.cards.DEFINITION_55 mtg_engine.cards.DEFINITION_56 mtg_engine.cards.DEFINITION_57 mtg_engine.cards.DEFINITION_58 mtg_engine.cards.DEFINITION_59


-- Lean creates discriminator equations lazily. Materialize them once in this
-- shared import so independent Game.apply branch proofs do not export duplicate
-- declarations when their modules are later composed.
run_meta do
  discard <| Lean.Meta.getEqnsFor? ``mtg_engine.Phase.read_discriminant

-- Both compact damage records and full spell programs call this dispatcher.
-- Generate its equations once before those independent refinements meet.
run_meta do
  discard <| Lean.Meta.getEqnsFor? ``mtg_engine.spells.Game.execute_instruction
  discard <| Lean.Meta.getEqnsFor? ``mtg_engine.spells.TargetSlot.select
  discard <| Lean.Meta.getEqnsFor? ``mtg_engine.spells.Quantity.value

run_meta do
  discard <| Lean.Meta.getEqnsFor? ``mtg_engine.interaction.ManaPool.empty
