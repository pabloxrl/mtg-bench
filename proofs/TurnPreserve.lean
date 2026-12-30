import TurnCleanup
import TurnState
import DeploymentInvariant
import SpellBoardTypes
import SpellTurnResources

open Aeneas Aeneas.Std mtg_engine
namespace TurnPreserve
open TurnCleanup

@[simp] theorem abstract_clear (s r : Seat) (h : Cleared s r) :
    TwoDeck.seat r = {TwoDeck.seat s with board := (TwoDeck.seat s).board.map TurnState.clear} := by
  cases h with
  | mk hl hh hlib hg hb =>
    simp only [TwoDeck.seat,hl,hh,hlib,hg,hb,List.map_map]
    simp [Function.comp_def,TwoDeck.permanent,TurnSeats.cleared,TurnState.clear,
      spells.Temporary.NONE,keywords.Keywords.NONE]

@[simp] theorem abstract_ready (s r : Seat) (h : Readied s r) :
    TwoDeck.seat r = {TwoDeck.seat s with board := (TwoDeck.seat s).board.map TurnState.ready} := by
  cases h with
  | mk hl hh hlib hg hb =>
    simp only [TwoDeck.seat,hl,hh,hlib,hg,hb,List.map_map]
    rfl

theorem Cleared.valid {s r white} (h : Cleared s r) (hv : TwoDeck.seatValid white (TwoDeck.seat s))
    (allowed : ∀ p ∈ s.board.val, SpellBoardTypes.Allowed p.card.val) :
    TwoDeck.seatValid white (TwoDeck.seat r) := by
  rw [abstract_clear s r h]
  apply TurnState.clear_seat hv
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact allowed q hq

theorem Readied.valid {s r white} (h : Readied s r) (hv : TwoDeck.seatValid white (TwoDeck.seat s)) :
    TwoDeck.seatValid white (TwoDeck.seat r) := by
  rw [abstract_ready s r h]
  exact TurnState.ready_seat hv

@[simp] theorem cleared_ids {s r} (h : Cleared s r) :
    r.board.val.map (fun p => p.id.val) = s.board.val.map (fun p => p.id.val) := by
  simp [h.board,List.map_map,TurnSeats.cleared]

@[simp] theorem readied_ids {s r} (h : Readied s r) :
    r.board.val.map (fun p => p.id.val) = s.board.val.map (fun p => p.id.val) := by
  simp [h.board,List.map_map,TurnSeats.ready]

/-- The extra draw budget is initialized at any valid opening state (turn one),
    independent of how many London mulligans have occurred. -/
theorem opening_budget {decks g} (h : DeploymentInvariant.Inv decks g) (ht : g.turn.val = 1) :
    TurnState.DrawBudget (TwoDeck.abstract g) := by
  have h0 := (h.valid.1 .one).2.2.2.1
  have h1 := (h.valid.1 .two).2.2.2.1
  simp only [TwoDeck.abstract] at h0 h1
  simp only [TurnState.DrawBudget,TwoDeck.abstract,ht]
  split <;> omega

structure Inv (decks : TwoDeck.Player → cards.Deck) (g : Game) : Prop extends DeploymentInvariant.Inv decks g where
  draws : TurnState.DrawBudget (TwoDeck.abstract g)
  permanents : SpellBoardTypes.Valid g

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : ∀ i, LegacyRegistry.Deck (OpeningRound.get decks i)) :
    Game.new seed decks ⦃ g => Inv (fun p => Opening.deckWhite (OpeningRound.get decks (OpeningInvariant.finPlayer p))) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  have hd := DeploymentInvariant.from_opening h legacy
  exact ⟨hd,opening_budget hd h.turn,SpellBoardTypes.opening _ g h⟩

theorem drawn_valid {white s} (h : TwoDeck.seatValid white (TwoDeck.seat s))
    (library hand : alloc.vec.Vec cards.Card) (c : cards.Card)
    (hl : library.val ++ [c] = s.library.val)
    (hh : hand.val = s.hand.val ++ [c]) :
    TwoDeck.seatValid white (TwoDeck.seat {s with library,hand}) := by
  have hd := TurnState.draw_seat h (library.val.map UScalar.val) c.val (by
    simpa [TwoDeck.seat,List.map_append] using congrArg (List.map UScalar.val) hl)
  simpa [TwoDeck.seat,hh,List.map_append] using hd

theorem advanced_valid {decks g r} (h : DeploymentInvariant.Inv decks g) (allowed : SpellBoardTypes.Valid g)
    (hp : g.phase = .Main2 ∨ g.phase = .Cleanup) (ho : g.outcome = none)
    (empty : g.stack.val = [])
    (ht : g.turn.val < 83) (hsmall : ¬7 < (seatAt g g.active).hand.length)
    (he : Effect g r) : TwoDeck.Valid decks (TwoDeck.abstract r) := by
  simp only [Effect,InteractionCleanup.Effect,hsmall,↓reduceIte] at he
  obtain ⟨s0,s1,ready,turn,h0,h1,hr,hturn,frame⟩ := he
  have hv0 := Cleared.valid h0 (by simpa [TwoDeck.abstract,empty] using h.valid.1 .one) (allowed 0)
  have hv1 := Cleared.valid h1 (by simpa [TwoDeck.abstract,empty] using h.valid.1 .two) (allowed 1)
  have hp' : (TwoDeck.abstract g).phase = .main2 ∨ (TwoDeck.abstract g).phase = .cleanup := by
    rcases hp with hp | hp <;> simp [TwoDeck.abstract,TwoDeck.phase,hp]
  have ho' : (TwoDeck.abstract g).outcome = none := by simp [TwoDeck.abstract,ho]
  have hids0 := cleared_ids h0
  have hids1 := cleared_ids h1
  have hrids := readied_ids hr
  let ss := ((g.seats.set 0#usize s0).set 1#usize s1).set
    (OpeningTransition.actorIndex (Foundation.other g.active)) ready
  let seats := fun p => TwoDeck.seat (TwoDeck.atPlayer ss p)
  cases ha : g.active
  all_goals
    simp [ha] at hr hrids
    have hvr := Readied.valid hr (by assumption)
    have hs : ∀ p, TwoDeck.seatValid (decks p) (seats p) := by
      intro p
      cases p
      all_goals
        simp [seats,ss,TwoDeck.atPlayer,ha,Foundation.other,
          OpeningTransition.actorIndex,Array.set_val_eq]
        first | exact hv0 | exact hv1 | exact hvr
    have hid : TwoDeck.boardIds {TwoDeck.abstract g with seats} =
        TwoDeck.boardIds (TwoDeck.abstract g) := by
      simp [TwoDeck.boardIds,seats,ss,TwoDeck.abstract,TwoDeck.atPlayer,
        TwoDeck.seat,List.map_map,TwoDeck.permanent,ha,Foundation.other,
        OpeningTransition.actorIndex,Array.set_val_eq,Function.comp_def,hrids,hids0,hids1]
    have hli : ∀ p, (seats p).life = ((TwoDeck.abstract g).seats p).life := by
      intro p
      cases p <;> simp [seats,ss,TwoDeck.abstract,TwoDeck.atPlayer,
        TwoDeck.seat,ha,Foundation.other,OpeningTransition.actorIndex,
        Array.set_val_eq,hr.life,h0.life,h1.life]
    have hab : TwoDeck.abstract r = TurnState.next (TwoDeck.abstract g) seats := by
      rw [frame]
      simp [TurnState.next,TwoDeck.abstract,TwoDeck.player,TwoDeck.phase,TwoDeck.priorityPoint,
        ha,Foundation.other,TwoDeck.other,hturn,seats,ss]
    rw [hab]
    apply TurnState.next_valid h.valid hp' ho' (by simp [TwoDeck.abstract,empty]) ht seats hs
    · simpa only [TurnState.next,TwoDeck.boardIds] using hid
    · exact hli

end TurnPreserve
