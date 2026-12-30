import InteractionInventoryResolution

open Aeneas Aeneas.Std mtg_engine

namespace InteractionManaInventory
open OpeningTransition OpeningActions InteractionActivation InteractionInventory

/-- Tapping a source changes no physical card, including when its position in
    the board differs from its permanent identifier. -/
theorem tapping_cards (board : alloc.vec.Vec Permanent) (n : Usize) (p : Permanent)
    (hp : board.val[n.val]? = some p) :
    (board.set n {p with tapped := true}).val.map Permanent.card = board.val.map Permanent.card := by
  have hn := (List.getElem?_eq_some_iff.mp hp).1
  have he := (List.getElem?_eq_some_iff.mp hp).2
  simp only [alloc.vec.Vec.set_val_eq, List.map_set]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_set]
    split
    · rename_i eq
      subst j
      simpa only [List.getElem_map] using congrArg Permanent.card he.symm
    · rfl

@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (empty : g.triggers.pending.val = [])
    (h : Conserved decks g) (id : U8) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hholder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.ActivateMana id ∈ actions.val)
    (hc : ∀ p ∈ (seat g).board.val, p.card.val < 34)
    (hu : ∀ p ∈ (seat g).board.val, ∀ q ∈ (seat g).board.val, p.id = q.id → p = q)
    (hsource : Action.ActivateMana id ∈ InteractionManaMenu.menu (pool g) (seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ Conserved decks r.2 ⦄ := by
  have total := seat_total decks g h g.actor
  rw [actor_seat] at total
  have hb : (seat g).board.length ≤ 40 := by omega
  apply WP.spec_mono (InteractionActivation.activates g id actions ho hholder hmenu hm hb hc hu hsource)
  intro r hr
  obtain ⟨hok, n, p, next, hp, hid, hnext, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  intro player
  have cards := tapping_cards (seat g).board n p hp
  have same : inventory {g with seats := g.seats.set (actorIndex g.actor) {seat g with board := (seat g).board.set n {p with tapped := true}}, mana := g.mana.set (actorIndex g.actor) next, priority := {g.priority with passed := false}} player = inventory g player := by
    cases ha : g.actor <;> cases player <;>
      simp [inventory, seatCards, actorIndex, seat, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, ha] at cards ⊢ <;> rw [cards]
  rw [same]
  exact h player

end InteractionManaInventory
