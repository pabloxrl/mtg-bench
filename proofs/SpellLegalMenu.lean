import LegacyRegistry
import ActivatedInventory
import SpellMainMenu
import SpellDomain

open Aeneas Aeneas.Std mtg_engine
namespace SpellLegalMenu
open InteractionActivation

noncomputable def menu (g : Game) : List Action :=
  if g.priority_point.isSome then SpellGameMenu.priority g else SpellMainMenu.menu g

/-- Exact, ordered legal spell menus for both main phases and every explicit
    priority window, including data-defined target filtering. -/
@[step] theorem legal (g : Game) (live : g.outcome = none)
    (empty : g.triggers.pending.val = [])
    (priority : InteractionInvariant.HasPriority g)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (seat g).board.length ≤ 40) (hac : ∀ p ∈ (seat g).board.val, p.card.val < 52)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 52) :
    Game.legal_actions g ⦃ r => r.length ≤ 417423442 ∧ r.val = menu g ⦄ := by
  cases point : g.priority_point with
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    simpa only [menu,point,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using
      SpellMainMenu.legal_order g live empty phase point hb hc unique
        (by simpa only [InteractionInventory.actor_seat] using ha)
        (by simpa only [InteractionInventory.actor_seat] using hac) hh hhand
  | some window =>
    simp only [Game.legal_actions,live,point,core.option.Option.is_some,
      Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte,
      TriggerPlacement.empty_actor_eq _ empty, bind_ok]
    apply WP.spec_mono (SpellGameMenu.priority_order g hb hc unique ha hac hh hhand)
    intro r hr
    exact ⟨by omega,by simpa [menu,point] using hr.2⟩

/-- The legacy menu domain follows from conserved forty-card inventory,
    global object identity and the explicit prior-recipe registry boundary. -/
@[step] theorem from_inventory (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (fresh : InteractionIdentity.Fresh g)
    (legacy : LegacyRegistry.Decks decks)
    (empty : g.triggers.pending.val = [])
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g) :
    Game.legal_actions g ⦃ r => r.length ≤ 417423442 ∧ r.val = menu g ⦄ := by
  have boards : ∀ p, (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40 := by
    intro p
    have count := InteractionInventory.seat_total decks g inventory p
    omega
  have supported : ∀ player, ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val,
      p.card.val < 52 := by
    intro player p hp
    apply LegacyRegistry.card_bound (decks player) (legacy player)
    apply (inventory player).mem_iff.mp
    simp only [InteractionInventory.inventory,InteractionInventory.seatCards,List.mem_append,List.mem_map]
    exact Or.inl (Or.inr ⟨p,hp,rfl⟩)
  have hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40 := by
    intro i; fin_cases i
    · exact boards .One
    · exact boards .Two
  have hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52 := by
    intro i; fin_cases i
    · exact supported .One
    · exact supported .Two
  have count := InteractionInventory.seat_total decks g inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  apply legal g live empty priority hb hc (SpellDomain.unique g fresh)
    (by simpa only [InteractionInventory.actor_seat] using boards g.actor)
    (by simpa only [InteractionInventory.actor_seat] using supported g.actor) (by omega)
  intro c hc
  apply LegacyRegistry.card_bound (decks g.actor) (legacy g.actor)
  apply (inventory g.actor).mem_iff.mp
  simp [InteractionInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat,hc]

@[step] theorem from_physical_inventory (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (fresh : InteractionIdentity.Fresh g)
    (legacy : LegacyRegistry.Decks decks)
    (empty : g.triggers.pending.val = [])
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g) :
    Game.legal_actions g ⦃ r => r.length ≤ 417423442 ∧ r.val = menu g ⦄ := by
  have boards : ∀ p, (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40 := by
    intro p
    have count := ActivatedInventory.seat_total decks g inventory p
    omega
  have supported : ∀ player, ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val,
      p.card.val < 52 := by
    intro player p hp
    apply LegacyRegistry.card_bound (decks player) (legacy player)
    apply (inventory player).mem_iff.mp
    simp only [ActivatedInventory.inventory,InteractionInventory.seatCards,List.mem_append,List.mem_map]
    exact Or.inl (Or.inr ⟨p,hp,rfl⟩)
  have hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40 := by
    intro i; fin_cases i
    · exact boards .One
    · exact boards .Two
  have hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52 := by
    intro i; fin_cases i
    · exact supported .One
    · exact supported .Two
  have count := ActivatedInventory.seat_total decks g inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  apply legal g live empty priority hb hc (SpellDomain.unique g fresh)
    (by simpa only [InteractionInventory.actor_seat] using boards g.actor)
    (by simpa only [InteractionInventory.actor_seat] using supported g.actor) (by omega)
  intro c hc
  apply LegacyRegistry.card_bound (decks g.actor) (legacy g.actor)
  apply (inventory g.actor).mem_iff.mp
  simp [ActivatedInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat,hc]

#print axioms from_inventory
#print axioms legal
end SpellLegalMenu
