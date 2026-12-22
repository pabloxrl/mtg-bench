import ActivatedMenuSafety
import SpellMainMenu

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFullMenu
open InteractionActivation

theorem not_cast (ability : registry.Ability) (hand : Usize) (targets : List Target)
    (payments : List interaction.ManaPool) (id : U8) (payment : interaction.ManaPool) (selected : Targets) :
    Action.Activate id payment selected ∉ InteractionCardCastMenu.cardChoices ability hand targets payments := by
  cases ability <;>
    simp [InteractionCardCastMenu.cardChoices,InteractionSpellCastMenu.casts,
      InteractionTargetMenu.choices,InteractionTargetMenu.seconds,SpellCastMenu.two]
  case Spell program =>
    cases program.targets <;>
      simp [InteractionCardCastMenu.cardChoices,InteractionSpellCastMenu.casts,
        InteractionTargetMenu.choices,InteractionTargetMenu.seconds,SpellCastMenu.two]

  case Damage first second =>
    intro x hx target ht
    split <;> simp

theorem not_hand (g : Game) (id : U8) (payment : interaction.ManaPool) (selected : Targets) :
    Action.Activate id payment selected ∉ InteractionGameOrder.casts g := by
  simp only [InteractionGameOrder.casts,InteractionHandOrder.menu,List.mem_flatMap]
  rintro ⟨index,_,here⟩
  unfold InteractionHandOrder.choice at here
  split at here
  · simp at here
  · split at here
    · exact not_cast _ _ _ _ _ _ _ here
    · simp at here

theorem not_mana (pool : interaction.ManaPool) (board : List Permanent)
    (id : U8) (payment : interaction.ManaPool) (selected : Targets) :
    Action.Activate id payment selected ∉ InteractionManaMenu.menu pool board := by
  simp only [InteractionManaMenu.menu,List.mem_flatMap]
  rintro ⟨source,_,here⟩
  split at here <;> simp_all

theorem not_land (played : Bool) (hand : List cards.Card) (count : Nat)
    (id : U8) (payment : interaction.ManaPool) (selected : Targets) :
    Action.Activate id payment selected ∉ InteractionLandMenu.menu played hand count := by
  simp only [InteractionLandMenu.menu,List.mem_flatMap]
  rintro ⟨index,_,here⟩
  unfold InteractionLandMenu.choice at here
  split at here
  · simp at here
  · split at here <;> simp_all

theorem priority_source (g : Game) (id : U8) (payment : interaction.ManaPool) (selected : Targets)
    (member : Action.Activate id payment selected ∈ SpellGameMenu.priority g) :
    Action.Activate id payment selected ∈ (seat g).board.val.flatMap
      (ActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) := by
  simpa [SpellGameMenu.priority,List.mem_append,List.mem_filter,not_mana,not_hand] using member

theorem main_source (g : Game) (id : U8) (payment : interaction.ManaPool) (selected : Targets)
    (member : Action.Activate id payment selected ∈ SpellMainMenu.menu g) :
    Action.Activate id payment selected ∈ (seat g).board.val.flatMap
      (ActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) := by
  unfold SpellMainMenu.menu at member
  split at member <;>
    simpa [List.mem_append,List.mem_filter,not_mana,not_hand,not_land] using member

@[step] theorem menu_preserves (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (actions : alloc.vec.Vec Action)
    (inventory : ActivatedInventory.Conserved decks g)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Activate id payment targets ∈ actions.val)
    (hb : (seat g).board.length ≤ 40)
    (cards : ∀ p ∈ (seat g).board.val, p.card.val < 52)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (ordered : actions.val = SpellGameMenu.priority g ∨ actions.val = SpellMainMenu.menu g)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedInventory.Conserved decks r.2 ⦄ := by
  have selected : Action.Activate id payment targets ∈ (seat g).board.val.flatMap
      (ActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) := by
    rcases ordered with priority | main
    · exact priority_source g id payment targets (by simpa only [priority] using hm)
    · exact main_source g id payment targets (by simpa only [main] using hm)
  exact ActivatedMenuSafety.board_preserves decks g id payment targets actions
    (InteractionTargetPool.targets g) inventory ho holder hmenu hm hb cards unique selected capacity

#print axioms menu_preserves
#print axioms priority_source
#print axioms main_source
#print axioms not_hand
end ActivatedFullMenu
