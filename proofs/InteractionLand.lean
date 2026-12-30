import InteractionInventoryResolution
import TriggerMenu

open Aeneas Aeneas.Std mtg_engine

namespace InteractionLand
open OpeningTransition OpeningActions InteractionActivation InteractionInventory

/-- A legal land play moves one card directly onto the battlefield and retains
priority. The counter capacity remains an explicit composition condition. -/
theorem plays (g : Game) (hand : Usize) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hholder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.PlayLand hand ∈ actions.val)
    (hh : (seat g).hand.length ≤ 40) (hi : hand.val < (seat g).hand.length)
    (hb : (seat g).board.length ≤ 40) (hid : g.next_id.val < 255) :
    Game.apply g g.actor (.PlayLand hand) ⦃ r =>
      r.1 = .Ok () ∧ ∃ remaining board next,
      remaining.val = (seat g).hand.val.eraseIdx hand.val ∧
      board.val = (seat g).board.val ++ [{id := g.next_id, card := (seat g).hand.val[hand.val]'hi, tapped := false, sick := true, damage := 0#u16, plus_one_counters := 0#u16, token := none, temporary := spells.Temporary.NONE}] ∧
      next.val = g.next_id.val + 1 ∧
      r.2 = {g with seats := g.seats.set (actorIndex g.actor) {seat g with hand := remaining, board := board}, next_id := next, land_played := true, priority := {g.priority with passed := false}} ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions (.PlayLand hand) ho hmenu hm
    (by simp [TriggerMenu.PlacementChoice])
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact]
  have ha := actor_index_bound g.actor
  step as ⟨s, back, hs, hback⟩
  have he : s = seat g := hs
  step with CardMoves.remove_spec s.hand hand (by simpa only [he] using hi)
    (by simpa only [he] using hh) as ⟨c, remaining, hc, hr⟩
  rw [hback]
  step as ⟨s2, back2, hs2, hback2⟩
  have he2 : s2 = {seat g with hand := remaining} := by
    simpa [he, Array.set_val_eq, List.getElem_set] using hs2
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  step as ⟨board, hboard⟩
  step as ⟨next, hn⟩
  rw [InteractionPriority.acted_refines]
  have same : InteractionPriority.same g.actor g.priority.holder = true := by
    rw [hholder]; cases g.actor <;> rfl
  rw [if_pos same]
  simp only [bind_ok, Option.isNone_none, ↓reduceIte, TriggerPlacement.empty_actor_eq _ empty]
  change WP.spec (Result.ok _) _
  rw [WP.spec_ok]
  refine ⟨rfl, remaining, board, next, ?_, ?_, hn, ?_⟩
  · simpa only [he] using hr
  · simpa [he2, hc, he, List.getElem?_eq_getElem hi] using hboard
  · rw [hback2, he2, he]
    dsimp only
    congr 1
    apply (Array.eq_iff _ _).mpr
    simp [Array.set_val_eq, List.set_set]

/-- Playing a land preserves each forty-card inventory and decision ownership.
    Deck conservation supplies the runtime vector bounds. -/
@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (protocol : InteractionInvariant.Protocol g)
    (point : InteractionInvariant.HasPriority g)
    (hand : Usize) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.PlayLand hand ∈ actions.val)
    (hi : hand.val < (seat g).hand.length) (hid : g.next_id.val < 255) :
    Game.apply g g.actor (.PlayLand hand) ⦃ r =>
      r.1 = .Ok () ∧ Conserved decks r.2 ∧ InteractionInvariant.Protocol r.2 ⦄ := by
  have total := seat_total decks g h g.actor
  rw [actor_seat] at total
  have hh : (seat g).hand.length ≤ 40 := by omega
  have hb : (seat g).board.length ≤ 40 := by omega
  apply WP.spec_mono (plays g hand actions ho (protocol.owner point) hmenu hm hh hi hb hid)
  intro r hr
  obtain ⟨hok, remaining, board, next, hr, hboard, hn, he⟩ := hr
  refine ⟨hok, ?_, ?_⟩
  · rw [he]
    intro player
    have moved := (move_to_tail (seat g).hand.val
      ((seat g).library.val ++ (seat g).graveyard.val ++ (seat g).board.val.map Permanent.card)
      hand.val hi).append_right (stackCards g.stack.val g.actor)
    have conserved : (inventory {g with seats := g.seats.set (actorIndex g.actor) {seat g with hand := remaining, board := board}, next_id := next, land_played := true, priority := {g.priority with passed := false}} player).Perm (inventory g player) := by
      cases ha : g.actor <;> cases player
      all_goals
        simp [inventory, seatCards, hr, hboard, ha, actorIndex, seat, TwoDeck.atPlayer,
          TwoDeck.player, Array.set_val_eq, List.append_assoc] at moved ⊢
      all_goals exact moved
    exact conserved.trans (h player)
  · rw [he]
    exact ⟨protocol.active, protocol.owner⟩

end InteractionLand
