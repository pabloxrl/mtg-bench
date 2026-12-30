import InteractionCleanup

open Aeneas Aeneas.Std mtg_engine
namespace InteractionDiscard
open OpeningTransition OpeningActions InteractionActivation InteractionInventory

def discarded (g : Game) (hand graveyard : alloc.vec.Vec cards.Card) :=
  {g with seats := g.seats.set (actorIndex g.actor) {seat g with hand := hand, graveyard := graveyard}}

theorem transfer (g : Game) (i : Usize) (hi : i.val < (seat g).hand.length)
    (hand graveyard : alloc.vec.Vec cards.Card)
    (hh : hand.val = (seat g).hand.val.eraseIdx i.val)
    (hg : graveyard.val = (seat g).graveyard.val ++ [(seat g).hand.val[i.val]!])
    (p : Player) : (inventory (discarded g hand graveyard) p).Perm (inventory g p) := by
  have hg' : graveyard.val = (seat g).graveyard.val ++ [(seat g).hand.val[i.val]'hi] := by
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hg
  have move := (move_to_tail (seat g).hand.val ((seat g).library.val ++ (seat g).graveyard.val) i.val hi).append_right
    ((seat g).board.val.map Permanent.card ++ stackCards g.stack.val g.actor)
  cases ha : g.actor <;> cases p
  all_goals simp [inventory, seatCards, discarded, hh, hg', seat, actorIndex, ha,
    TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.append_assoc,
    List.getElem?_eq_getElem hi] at move ⊢
  all_goals exact move

/-- Cleanup discards conserve inventories, including the final discard that
    clears damage, untaps, and opens the next upkeep window. -/
@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (i : Usize) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Discard i ∈ actions.val)
    (hi : i.val < (seat g).hand.length) (ht : g.turn.val < 65535) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ Conserved decks r.2 ⦄ := by
  have total := seat_total decks g h g.actor
  rw [actor_seat] at total
  have hh : (seat g).hand.length ≤ 40 := by omega
  have hg : (seat g).graveyard.length ≤ 40 := by omega
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact]
  have ha := actor_index_bound g.actor
  step as ⟨s, back, hs, hback⟩
  have he : s = seat g := hs
  rw [he]
  step with CardMoves.remove_spec (seat g).hand i hi hh as ⟨c, hand, hc, hhand⟩
  rw [hback]
  step as ⟨s2, back2, hs2, hback2⟩
  have he2 : s2 = {seat g with hand := hand} := by
    simpa [Array.set_val_eq, List.getElem_set] using hs2
  rw [he2]
  step as ⟨grave, hgrave⟩
  simp only [hback2]
  have hset : (g.seats.set (actorIndex g.actor) {seat g with hand := hand}).set
      (actorIndex g.actor) {seat g with hand := hand, graveyard := grave} =
      (discarded g hand grave).seats := by
    apply (Array.eq_iff _ _).mpr
    simp [discarded, Array.set_val_eq, List.set_set]
  rw [hset]
  have conserved : Conserved decks (discarded g hand grave) := by
    intro p
    exact (transfer g i hi hand grave hhand (by simpa only [hc] using hgrave) p).trans (h p)
  have checked := InteractionCleanup.preserves decks (discarded g hand grave) conserved ht
  simp only [discarded, ho] at checked
  simp only [discarded]
  step with checked as ⟨after,preserved⟩
  change (if after.outcome.isNone then (do
    let actor ← triggers.Batch.actor after.triggers
    match actor with
    | none => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),after)
    | some player => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),{after with actor := player}))
    else .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),after))
      ⦃ r => r.1 = .Ok () ∧ Conserved decks r.2 ⦄
  by_cases live : after.outcome.isNone = true
  · simp only [live, ↓reduceIte]
    step with TriggerPlacement.actor_total after.triggers as ⟨actor,_⟩
    cases actor with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,preserved⟩
    | some player =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,fun p => preserved p⟩
  · simp only [live, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨True.intro,preserved⟩

end InteractionDiscard
