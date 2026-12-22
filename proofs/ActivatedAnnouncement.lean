import ActivatedInventory
import ActivatedRegistry
import ActivatedSource
import ActivatedZeroCost

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAnnouncement
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

/-- For a registered program ability, successful preparation follows from the
    declarative tap eligibility and exact payment relation. -/
theorem preparation (p : Permanent) (ability : activated.Ability)
    (program : spells.Program) (pool payment : interaction.ManaPool)
    (registered : p.card.val < 52)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (effect : ability.effect = .Program program)
    (eligible : ActivatedCosts.eligible ability (ActivatedSource.snapshot p) = true)
    (payable : InteractionMana.Payable ability.cost.mana pool payment) :
    ∃ paid, activated.Ability.prepare ability (ActivatedSource.snapshot p) pool payment = .ok (some paid) := by
  have checked := ActivatedCosts.program_available ability (ActivatedSource.snapshot p) pool payment program
    (ActivatedRegistry.valid p.card registered ability definition) effect
  have returns {α : Type} {m : Result α} {P : α → Prop}
      (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
    cases m using Result.cases <;> simp_all
  obtain ⟨value,result,available⟩ := returns checked
  have present := available.mpr ⟨eligible,payable⟩
  cases value with
  | none => simp at present
  | some paid => exact ⟨paid,result⟩

/-- Registered mana abilities pay zero and add one green mana immediately;
    capacity and tap eligibility establish successful preparation. -/
theorem mana_preparation (p : Permanent) (ability : activated.Ability)
    (kind : U8) (amount : U16) (pool payment : interaction.ManaPool)
    (registered : p.card.val < 52)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (effect : ability.effect = .Mana kind amount)
    (eligible : ActivatedCosts.eligible ability (ActivatedSource.snapshot p) = true)
    (payable : InteractionMana.Payable ability.cost.mana pool payment)
    (capacity : (InteractionMana.amounts pool)[4]! < 65535) :
    ∃ paid, activated.Ability.prepare ability (ActivatedSource.snapshot p) pool payment = .ok (some paid) := by
  have shape := ActivatedRegistry.mana_shape p.card registered ability kind amount definition effect
  subst ability
  have paymentZero := ActivatedZeroCost.payable_only_zero pool payment payable
  subst payment
  have checked := ActivatedMana.prepare_source (4 : Fin 6) (ActivatedSource.snapshot p) pool
  have returns {α : Type} {m : Result α} {P : α → Prop}
      (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
    cases m using Result.cases <;> simp_all
  obtain ⟨value,result,available⟩ := returns checked
  have present := available.mpr ⟨eligible,capacity⟩
  cases value with
  | none => simp at present
  | some paid => exact ⟨paid,result⟩

/-- The actual Game.apply activation preserves the initialized physical inventory;
    cost execution is derived from registered data and declarative affordability. -/
@[step] theorem program_preserves (decks : Player → cards.Deck) (g : Game)
    (p : Permanent) (payment : interaction.ManaPool) (targets : Targets)
    (ability : activated.Ability) (program : spells.Program) (actions : alloc.vec.Vec Action)
    (inventory : ActivatedInventory.Conserved decks g)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Activate p.id payment targets ∈ actions.val)
    (hb : (seat g).board.length ≤ 40) (member : p ∈ (seat g).board.val)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (registered : p.card.val < 52)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (effect : ability.effect = .Program program)
    (eligible : ActivatedCosts.eligible ability (ActivatedSource.snapshot p) = true)
    (payable : InteractionMana.Payable ability.cost.mana (pool g) payment)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedInventory.Conserved decks r.2 ⦄ := by
  obtain ⟨paid,hpaid⟩ := preparation p ability program (pool g) payment registered definition effect eligible payable
  have accessor : activated.Card.activation p.card = .ok (some ability) := by
    simp [activated.Card.activation, Mana.catalog_facts_refines p.card registered, definition]
  apply WP.spec_mono (ActivatedInventory.preserves g p payment targets ability
    (ActivatedSource.snapshot p) paid actions ho holder hmenu hm hb member unique
    accessor (ActivatedSource.refines p registered) hpaid capacity)
  intro r hr
  refine ⟨hr.1, ?_⟩
  intro player
  rw [hr.2 player]
  exact inventory player

@[step] theorem mana_preserves (decks : Player → cards.Deck) (g : Game)
    (p : Permanent) (payment : interaction.ManaPool) (targets : Targets)
    (ability : activated.Ability) (kind : U8) (amount : U16) (actions : alloc.vec.Vec Action)
    (inventory : ActivatedInventory.Conserved decks g)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Activate p.id payment targets ∈ actions.val)
    (hb : (seat g).board.length ≤ 40) (member : p ∈ (seat g).board.val)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (registered : p.card.val < 52)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (effect : ability.effect = .Mana kind amount)
    (eligible : ActivatedCosts.eligible ability (ActivatedSource.snapshot p) = true)
    (payable : InteractionMana.Payable ability.cost.mana (pool g) payment)
    (manaCapacity : (InteractionMana.amounts (pool g))[4]! < 65535)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedInventory.Conserved decks r.2 ⦄ := by
  obtain ⟨paid,hpaid⟩ := mana_preparation p ability kind amount (pool g) payment registered definition effect eligible payable manaCapacity
  have accessor : activated.Card.activation p.card = .ok (some ability) := by
    simp [activated.Card.activation, Mana.catalog_facts_refines p.card registered, definition]
  apply WP.spec_mono (ActivatedInventory.preserves g p payment targets ability
    (ActivatedSource.snapshot p) paid actions ho holder hmenu hm hb member unique
    accessor (ActivatedSource.refines p registered) hpaid capacity)
  intro r hr
  refine ⟨hr.1, ?_⟩
  intro player
  rw [hr.2 player]
  exact inventory player

#print axioms mana_preparation
#print axioms mana_preserves
#print axioms program_preserves
#print axioms preparation
end ActivatedAnnouncement
