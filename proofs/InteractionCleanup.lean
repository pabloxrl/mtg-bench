import InteractionDraw
import TurnSeats

open Aeneas Aeneas.Std mtg_engine
namespace InteractionCleanup
open OpeningTransition InteractionInventory

def seatAt (g : Game) (p : Player) := TwoDeck.atPlayer g.seats (TwoDeck.player p)

structure Cleared (s r : Seat) : Prop where
  life : r.life = s.life
  hand : r.hand = s.hand
  library : r.library = s.library
  graveyard : r.graveyard = s.graveyard
  board : r.board.val = s.board.val.map TurnSeats.cleared

structure Readied (s r : Seat) : Prop where
  life : r.life = s.life
  hand : r.hand = s.hand
  library : r.library = s.library
  graveyard : r.graveyard = s.graveyard
  board : r.board.val = s.board.val.map TurnSeats.ready

/-- Cleanup now opens upkeep priority after clearing damage and untapping.
    Drawing belongs to the later upkeep boundary, not to this transition. -/
def Effect (g r : Game) : Prop :=
  if 7 < (seatAt g g.active).hand.length then r = g else
  ∃ (s0 s1 ready : Seat) (turn : U16),
    Cleared (TwoDeck.atPlayer g.seats .one) s0 ∧
    Cleared (TwoDeck.atPlayer g.seats .two) s1 ∧
    Readied (if g.active = .One then s1 else s0) ready ∧
    turn.val = g.turn.val + 1 ∧
    r = {g with seats := ((g.seats.set 0#usize s0).set 1#usize s1).set (actorIndex (Foundation.other g.active)) ready, active := Foundation.other g.active, actor := Foundation.other g.active, turn := turn, phase := .Main1, land_played := false, priority_point := some .Upkeep, priority := ⟨Foundation.other g.active, Foundation.other g.active, false⟩}

@[step] theorem cleanup (g : Game)
    (hb : ∀ p, (seatAt g p).board.length ≤ 40)
    (ht : g.turn.val < 65535) :
    Game.cleanup g ⦃ r => Effect g r ⦄ := by
  unfold Game.cleanup
  rw [player_index_exact]
  simp only [bind_ok]
  have hidx := actor_index_bound g.active
  step as ⟨s, hs⟩
  have he : s = seatAt g g.active := by
    cases ha : g.active <;> simpa [seatAt, TwoDeck.atPlayer, TwoDeck.player, ha, actorIndex] using hs
  rw [he]
  by_cases hlarge : 7 < (seatAt g g.active).hand.length
  · have hc : alloc.vec.Vec.len (seatAt g g.active).hand > 7#usize := by scalar_tac
    simp [hc, Effect, hlarge]
  · have hc : ¬alloc.vec.Vec.len (seatAt g g.active).hand > 7#usize := by scalar_tac
    simp only [hc, ↓reduceIte]
    step as ⟨s0, back0, hs0, hback0⟩
    have he0 : s0 = TwoDeck.atPlayer g.seats .one := by simpa [TwoDeck.atPlayer] using hs0
    rw [he0]
    step with TurnSeats.clear (TwoDeck.atPlayer g.seats .one) (by simpa [seatAt,TwoDeck.player] using hb .One) as ⟨c0, hc0life, hc0hand, hc0lib, hc0grave, hc0board⟩
    rw [hback0]
    step as ⟨s1, back1, hs1, hback1⟩
    have he1 : s1 = TwoDeck.atPlayer g.seats .two := by
      simpa [TwoDeck.atPlayer, Array.set_val_eq] using hs1
    rw [he1]
    step with TurnSeats.clear (TwoDeck.atPlayer g.seats .two) (by simpa [seatAt,TwoDeck.player] using hb .Two) as ⟨c1, hc1life, hc1hand, hc1lib, hc1grave, hc1board⟩
    rw [Foundation.player_other_refines]
    simp only [bind_ok]
    simp only [interaction.PriorityWindow.new, bind_ok]
    step as ⟨turn, hturn⟩
    rw [player_index_exact]
    simp only [bind_ok, hback1]
    have hnidx := actor_index_bound (Foundation.other g.active)
    step as ⟨next, backnext, hnext, hbacknext⟩
    have hn : next = if g.active = .One then c1 else c0 := by
      cases ha : g.active <;>
        simpa [ha, Foundation.other, actorIndex, Array.set_val_eq] using hnext
    have hnb : next.board.length ≤ 40 := by
      rw [hn]; split
      · have hb1 := hb .Two
        simpa [hc1board, seatAt, TwoDeck.player] using hb1
      · have hb0 := hb .One
        simpa [hc0board, seatAt, TwoDeck.player] using hb0
    step with TurnSeats.untap next hnb as ⟨ready, hrlife, hrhand, hrlib, hrgrave, hrboard⟩
    simp only [Game.open_priority, interaction.PriorityWindow.new, bind_ok, hbacknext]
    change WP.spec (Result.ok _) _
    rw [WP.spec_ok]
    simp only [Effect, hlarge, ↓reduceIte]
    refine ⟨c0, c1, ready, turn, ⟨hc0life, hc0hand, hc0lib, hc0grave, hc0board⟩,
      ⟨hc1life, hc1hand, hc1lib, hc1grave, hc1board⟩, ?_, hturn, rfl⟩
    rw [← hn]
    exact ⟨hrlife, hrhand, hrlib, hrgrave, hrboard⟩

theorem Cleared.cards {s r : Seat} (h : Cleared s r) : seatCards r = seatCards s := by
  simp [seatCards, h.hand, h.library, h.graveyard, h.board, List.map_map, Function.comp_def, TurnSeats.cleared]

theorem Readied.cards {s r : Seat} (h : Readied s r) : seatCards r = seatCards s := by
  simp [seatCards, h.hand, h.library, h.graveyard, h.board, List.map_map, Function.comp_def, TurnSeats.ready]

theorem effect_preserves (g r : Game) (he : Effect g r) (p : Player) : inventory r p = inventory g p := by
  unfold Effect at he
  split at he
  · subst r; rfl
  · obtain ⟨s0, s1, ready, turn, h0, h1, hr, ht, he⟩ := he
    subst r
    have c0 := h0.cards
    have c1 := h1.cards
    have cr := hr.cards
    cases ha : g.active <;> cases p
    all_goals simp [inventory, seatAt, TwoDeck.atPlayer, TwoDeck.player, Foundation.other,
      actorIndex, Array.set_val_eq, ha] at cr c0 c1 ⊢
    all_goals first | exact c0 | exact c1 | rw [cr, c0] | rw [cr, c1]

theorem effect_protocol (g r : Game) (h : InteractionInvariant.Protocol g) (he : Effect g r) :
    InteractionInvariant.Protocol r := by
  unfold Effect at he
  split at he
  · subst r; exact h
  · obtain ⟨s0, s1, ready, turn, h0, h1, hr, ht, he⟩ := he
    subst r
    exact ⟨rfl, fun _ => rfl⟩

@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (ht : g.turn.val < 65535) :
    Game.cleanup g ⦃ r => Conserved decks r ⦄ := by
  have hb : ∀ p, (seatAt g p).board.length ≤ 40 := by
    intro p
    have count := seat_total decks g h p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40
    omega
  apply WP.spec_mono (cleanup g hb ht)
  intro r hr p
  rw [effect_preserves g r hr p]
  exact h p

end InteractionCleanup
