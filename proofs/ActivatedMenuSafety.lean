import ActivatedOuter
import ActivatedAnnouncement

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedMenuSafety
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

/-- A generated non-mana activation identifies its source, preserves the exact
    chosen payment, and has checked eligibility, affordability and target legality. -/
theorem program_choice (g : Game) (p : Permanent) (ability : activated.Ability)
    (pool payment : interaction.ManaPool) (targets : List Target)
    (program : spells.Program) (id : U8) (chosen : interaction.ManaPool) (selected : Targets)
    (effect : ability.effect = .Program program)
    (member : Action.Activate id chosen selected ∈ ActivatedPerSource.perPayment g p ability pool targets payment) :
    id = p.id ∧ chosen = payment ∧
      ActivatedCosts.eligible ability (ActivatedSource.snapshot p) = true ∧
      InteractionMana.Payable ability.cost.mana pool payment ∧
      ActivatedMenu.accepted g ability.effect selected = true := by
  classical
  simp only [ActivatedPerSource.perPayment,effect,ActivatedPayments.programActions] at member
  split at member
  · rename_i eligible
    simp only [ActivatedMenu.choices,List.mem_map,List.mem_filter] at member
    obtain ⟨selection,⟨_,legal⟩,eq⟩ := member
    cases eq
    exact ⟨rfl,rfl,eligible.1,eligible.2,by simpa only [effect] using legal⟩
  · simp at member

/-- The ordered per-source menu discharges cost/target prerequisites for the
    payment carried by the selected runtime action. -/
theorem program_menu (g : Game) (p : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : List Target)
    (program : spells.Program) (id : U8) (chosen : interaction.ManaPool) (selected : Targets)
    (effect : ability.effect = .Program program)
    (member : Action.Activate id chosen selected ∈ ActivatedPerSource.menu g p ability pool targets) :
    id = p.id ∧ ActivatedCosts.eligible ability (ActivatedSource.snapshot p) = true ∧
      InteractionMana.Payable ability.cost.mana pool chosen ∧
      ActivatedMenu.accepted g ability.effect selected = true := by
  simp only [ActivatedPerSource.menu,List.mem_flatMap] at member
  obtain ⟨payment,_,here⟩ := member
  obtain ⟨idEq,payEq,eligible,payable,legal⟩ := program_choice g p ability pool payment targets program id chosen selected effect here
  subst payment
  exact ⟨idEq,eligible,payable,legal⟩

theorem ordered_payable (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (bound : cost.generic.val ≤ 6) (payment : interaction.ManaPool)
    (member : payment ∈ (InteractionPaymentOrder.payments (InteractionMana.amounts pool) cost).map InteractionPaymentOrder.decode) :
    InteractionMana.Payable cost pool payment := by
  have checked := WP.spec_and (InteractionPaymentExact.payments_exact pool cost bound)
    (InteractionPaymentOrder.payments_exact_order pool cost bound)
  have returns {α : Type} {m : Result α} {P : α → Prop}
      (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
    cases m using Result.cases <;> simp_all
  obtain ⟨result,_,⟨_,payable⟩,order⟩ := returns checked
  exact (payable payment).mp (by simpa only [order] using member)

/-- Mana-menu membership establishes exact payment, tap eligibility and the
    overflow guard, and permits no target. -/
theorem mana_menu (g : Game) (p : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : List Target)
    (kind : U8) (amount : U16) (id : U8) (chosen : interaction.ManaPool) (selected : Targets)
    (registered : p.card.val < 52)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (effect : ability.effect = .Mana kind amount)
    (member : Action.Activate id chosen selected ∈ ActivatedPerSource.menu g p ability pool targets) :
    id = p.id ∧ selected = .None ∧
      ActivatedCosts.eligible ability (ActivatedSource.snapshot p) = true ∧
      InteractionMana.Payable ability.cost.mana pool chosen ∧
      (InteractionMana.amounts pool)[4]! < 65535 := by
  simp only [ActivatedPerSource.menu,List.mem_flatMap] at member
  obtain ⟨payment,listed,here⟩ := member
  have payable := ordered_payable pool ability.cost.mana
    (ActivatedRegistry.generic_bound p.card registered ability definition) payment listed
  simp only [ActivatedPerSource.perPayment,effect] at here
  split at here
  · rename_i eligible
    simp only [List.mem_singleton,Action.Activate.injEq] at here
    obtain ⟨idEq,payEq,targetEq⟩ := here
    simp only [Bool.and_eq_true,decide_eq_true_eq] at eligible
    exact ⟨idEq,targetEq,eligible.1,by simpa only [payEq] using payable,eligible.2⟩
  · simp at here

@[step] theorem program_menu_preserves (decks : Player → cards.Deck) (g : Game)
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
    (targetPool : List Target)
    (selected : Action.Activate p.id payment targets ∈ ActivatedPerSource.menu g p ability (pool g) targetPool)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedInventory.Conserved decks r.2 ⦄ := by
  obtain ⟨_,eligible,payable,_⟩ := program_menu g p ability (pool g) targetPool program p.id payment targets effect selected
  exact ActivatedAnnouncement.program_preserves decks g p payment targets ability program actions
    inventory ho holder hmenu hm hb member unique registered definition effect eligible payable capacity

@[step] theorem mana_menu_preserves (decks : Player → cards.Deck) (g : Game)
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
    (targetPool : List Target)
    (selected : Action.Activate p.id payment targets ∈ ActivatedPerSource.menu g p ability (pool g) targetPool)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedInventory.Conserved decks r.2 ⦄ := by
  obtain ⟨_,_,eligible,payable,manaCapacity⟩ := mana_menu g p ability (pool g) targetPool kind amount p.id payment targets registered definition effect selected
  exact ActivatedAnnouncement.mana_preserves decks g p payment targets ability kind amount actions
    inventory ho holder hmenu hm hb member unique registered definition effect eligible payable manaCapacity capacity

/-- The game-level board scan only emits actions belonging to a registered
    activated definition on a concrete battlefield source. -/
theorem board_source (g : Game) (pool : interaction.ManaPool) (targets : List Target)
    (board : List Permanent) (action : Action)
    (member : action ∈ board.flatMap (ActivatedOuter.sourceActions g pool targets)) :
    ∃ source ∈ board, ∃ ability,
      (Mana.facts source.card).ability = .Activated ability ∧
      action ∈ ActivatedPerSource.menu g source ability pool targets := by
  simp only [List.mem_flatMap] at member
  obtain ⟨source,present,here⟩ := member
  unfold ActivatedOuter.sourceActions at here
  split at here
  · simp at here
  next physical =>
    cases definition : (Mana.facts source.card).ability <;> simp only [definition] at here
    all_goals first
      | exact ⟨source,present,_,definition,here⟩
      | simp at here

/-- A board-generated activation has an executable registered source and
    preserves physical inventory for either supported effect family. -/
@[step] theorem board_preserves (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (actions : alloc.vec.Vec Action) (targetPool : List Target)
    (inventory : ActivatedInventory.Conserved decks g)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Activate id payment targets ∈ actions.val)
    (hb : (seat g).board.length ≤ 40)
    (cards : ∀ p ∈ (seat g).board.val, p.card.val < 52)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (selected : Action.Activate id payment targets ∈
      (seat g).board.val.flatMap (ActivatedOuter.sourceActions g (pool g) targetPool))
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedInventory.Conserved decks r.2 ⦄ := by
  obtain ⟨p,member,ability,definition,chosen⟩ := board_source g (pool g) targetPool _ _ selected
  have registered := cards p member
  cases effect : ability.effect with
  | Mana kind amount =>
    have ident := (mana_menu g p ability (pool g) targetPool kind amount id payment targets
      registered definition effect chosen).1
    subst id
    exact mana_menu_preserves decks g p payment targets ability kind amount actions inventory ho holder
      hmenu hm hb member unique registered definition effect targetPool chosen capacity
  | Program program =>
    have ident := (program_menu g p ability (pool g) targetPool program id payment targets effect chosen).1
    subst id
    exact program_menu_preserves decks g p payment targets ability program actions inventory ho holder
      hmenu hm hb member unique registered definition effect targetPool chosen capacity

#print axioms board_preserves
#print axioms board_source
#print axioms mana_menu_preserves
#print axioms ordered_payable
#print axioms mana_menu
#print axioms program_menu_preserves
#print axioms program_menu
#print axioms program_choice
end ActivatedMenuSafety
