import InteractionResolutionDomain

open Aeneas Aeneas.Std mtg_engine
namespace InteractionInventoryBridge
open InteractionInventory

theorem stack_map (stack : List StackSpell) (p : Player) :
    (stackCards stack p).map (fun c => c.val) =
      ((stack.map (fun spell => (spell.card.val,TwoDeck.player spell.controller))).filter
        (fun spell => spell.2 == TwoDeck.player p)).map Prod.fst := by
  induction stack with
  | nil => simp [stackCards]
  | cons spell rest ih =>
    cases p <;> cases controller : spell.controller <;>
      simp_all [stackCards,TwoDeck.player]

theorem inventory_map (g : Game) (p : Player) :
    (inventory g p).map (fun c => c.val) =
      TwoDeck.allCards ((TwoDeck.abstract g).seats (TwoDeck.player p)) ++
        (((TwoDeck.abstract g).stack.filter (fun spell => spell.2 == TwoDeck.player p)).map Prod.fst) := by
  simp [inventory,seatCards,TwoDeck.allCards,TwoDeck.abstract,TwoDeck.seat,
    List.map_map,Function.comp_def,stack_map,TwoDeck.permanent]

theorem deck_map (d : cards.Deck) : (Foundation.deckList d).map (fun c => c.val) = TwoDeck.deck d := by
  cases d <;> simp [Foundation.deckList,TwoDeck.deck,List.range_succ]

theorem conserved {decks g} (h : DeploymentInvariant.Inv decks g) :
    Conserved (fun p => decks (TwoDeck.player p)) g := by
  intro p
  apply (List.map_perm_map_iff (f := fun c : cards.Card => c.val) (by intro a b same; scalar_tac)).mp
  rw [inventory_map,deck_map]
  exact (h.valid.1 (TwoDeck.player p)).1

theorem cards {decks : TwoDeck.Player → cards.Deck} {g} (h : Conserved (fun p => decks (TwoDeck.player p)) g) :
    ∀ p : TwoDeck.Player,
      (TwoDeck.allCards ((TwoDeck.abstract g).seats p) ++
        (((TwoDeck.abstract g).stack.filter (fun spell => spell.2 == p)).map Prod.fst)).Perm (TwoDeck.deck (decks p)) := by
  intro p
  cases p
  · have mapped := (h .One).map (fun c => c.val)
    simpa only [inventory_map,deck_map,TwoDeck.player] using mapped
  · have mapped := (h .Two).map (fun c => c.val)
    simpa only [inventory_map,deck_map,TwoDeck.player] using mapped

theorem budget (g : Game) :
    InteractionObjectBudget.Budget g ↔ DeploymentState.Budget (TwoDeck.abstract g) := by
  simp [InteractionObjectBudget.Budget,InteractionObjectBudget.used,DeploymentState.Budget,
    DeploymentState.used,TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer]

end InteractionInventoryBridge
