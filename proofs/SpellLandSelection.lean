import SpellLegalMenu

open Aeneas Aeneas.Std mtg_engine
namespace SpellLandSelection
open InteractionActivation

theorem no_land_choices (ability : registry.Ability) (hand i : Usize)
    (targets : List Target) (payments : List interaction.ManaPool) :
    Action.PlayLand i ∉ InteractionCardCastMenu.cardChoices ability hand targets payments := by
  cases ability <;> simp only [InteractionCardCastMenu.cardChoices]
  all_goals try simp
  all_goals try
    simp [InteractionSpellCastMenu.casts,InteractionTargetMenu.choices,InteractionTargetMenu.seconds]
  all_goals try (split <;> simp_all [InteractionSpellCastMenu.casts,InteractionTargetMenu.choices,InteractionTargetMenu.seconds])
  all_goals intro payment hp target ht
  all_goals split <;> simp [List.mem_flatMap]
  all_goals intro second hs
  all_goals split <;> simp_all

theorem no_land_casts (g : Game) (i : Usize) : Action.PlayLand i ∉ InteractionGameOrder.casts g := by
  simp only [InteractionGameOrder.casts,InteractionHandOrder.menu,List.mem_flatMap,not_exists,not_and]
  intro j hj
  unfold InteractionHandOrder.choice
  split
  · simp
  · split
    · exact no_land_choices _ _ _ _ _
    · simp

theorem no_land_activations (g : Game) (pool : interaction.ManaPool) (targets : List Target)
    (board : List Permanent) (i : Usize) :
    Action.PlayLand i ∉ board.flatMap (ActivatedOuter.sourceActions g pool targets) := by
  simp only [List.mem_flatMap,not_exists,not_and]
  intro p hp
  unfold ActivatedOuter.sourceActions
  cases definition : (Mana.facts p.card).ability <;> try simp
  case Activated ability =>
    simp only [ActivatedPerSource.menu,List.mem_flatMap,not_exists,not_and]
    intro payment listed
    unfold ActivatedPerSource.perPayment
    cases effect : ability.effect
    · simp only
      split <;> simp
    · simp only [ActivatedPayments.programActions]
      split <;> simp [ActivatedMenu.choices]

theorem selected (g : Game) (i : Usize) (hh : (seat g).hand.length ≤ 40)
    (hm : Action.PlayLand i ∈ SpellMainMenu.menu g) :
    InteractionGameCastMenu.sorcery g = true ∧ g.land_played = false ∧
      ∃ c, (seat g).hand.val[i.val]? = some c ∧ InteractionLandMenu.land c = true := by
  simp only [SpellMainMenu.menu,List.mem_append,List.mem_filter] at hm
  rcases hm with ((⟨lands | cast,_⟩ | activation) | mana) | control
  · split at lands
    · obtain ⟨c,selected,land,unused⟩ := InteractionLandMenu.selected g.land_played (seat g).hand.val i hh lands
      exact ⟨by assumption,unused,c,selected,land⟩
    · simp at lands
  · exact False.elim (no_land_casts g i cast)
  · exact False.elim (no_land_activations _ _ _ _ i activation)
  · exact False.elim (InteractionMainMenu.no_land_mana _ _ i mana)
  · simp at control

/-- The selected land index comes from the actual full-catalog filtered menu. -/
theorem from_inventory (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (fresh : InteractionIdentity.Fresh g)
    (legacy : LegacyRegistry.Decks decks)
    (live : g.outcome = none) (phase : g.phase = .Main1 ∨ g.phase = .Main2)
    (point : g.priority_point = none) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (i : Usize) (hm : Action.PlayLand i ∈ actions.val) :
    InteractionGameCastMenu.sorcery g = true ∧ g.land_played = false ∧
      ∃ c, (seat g).hand.val[i.val]? = some c ∧ c.val < 52 := by
  have empty := TriggerMenu.ordinary_empty g actions (.PlayLand i) live menu hm
    (by simp [TriggerMenu.PlacementChoice])
  have checked := SpellLegalMenu.from_inventory decks g inventory fresh legacy empty live (Or.inr phase)
  rw [menu,WP.spec_ok] at checked
  have count := InteractionInventory.seat_total decks g inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  have eq : actions.val = SpellMainMenu.menu g := by simpa [SpellLegalMenu.menu,point] using checked.2
  rw [eq] at hm
  obtain ⟨timing,unused,c,selected,_⟩ := SpellLandSelection.selected g i (by omega) hm
  refine ⟨timing,unused,c,selected,?_⟩
  apply InteractionInventory.supported_legacy decks g inventory legacy g.actor
  have mem := List.mem_of_getElem? selected
  simp [InteractionInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat,mem]

#print axioms from_inventory
end SpellLandSelection
