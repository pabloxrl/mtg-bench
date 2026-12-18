import DeploymentAPI
import DeploymentState
import ManaChoices
import AdvancedClock

-- Automatic source selection below is the extracted legacy replay adapter.
-- Runtime pool-payment refinement is in InteractionMana; new casting composition remains separate.

open Aeneas Aeneas.Std mtg_engine

namespace DeploymentInvariant
open DeploymentAPI Deployment Opening OpeningRound OpeningActions OpeningInvariant OpeningTransition

structure Inv (decks : TwoDeck.Player → cards.Deck) (g : Game) : Prop where
  valid : TwoDeck.Valid decks (TwoDeck.abstract g)
  budget : DeploymentState.Budget (TwoDeck.abstract g)
  clock : TwoDeck.LifeClock (TwoDeck.abstract g)

theorem abstract_tapped (board : List mtg_engine.Permanent) (ids : List Nat) :
    (tapped board ids).map TwoDeck.permanent =
      DeploymentState.tap (board.map TwoDeck.permanent) ids := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < board.length := by simpa using h1
    have him : i < (board.map TwoDeck.permanent).length := by simpa using hi
    simp only [List.getElem_map, tapped_get board ids i hi,
      DeploymentState.tap_get _ ids i him]
    split <;> rfl

@[simp] theorem card_default (o : Option cards.Card) :
    (o.getD default).val = (o.map UScalar.val).getD 0 := by
  cases o <;> rfl

@[simp] theorem card_at (l : List cards.Card) (i : Nat) :
    (l[i]!).val = (l.map UScalar.val)[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases he : l[i]? <;> rfl

theorem abstract_effect (g : Game) (i : Usize) (land : Bool) (ids : List Nat) (g' : Game)
    (ha : g.actor = g.active) (hi : i.val < (seat g).hand.length)
    (he : Effect g i land ids g') :
    TwoDeck.abstract g' = DeploymentState.deploy (TwoDeck.abstract g) i.val ids land := by
  rcases he with ⟨hand, board, next, hh, hb, hn, rfl⟩
  have hic : i.val < (seat g).hand.val.length := by simpa using hi
  have him : i.val < ((seat g).hand.val.map UScalar.val).length := by simpa using hic
  have hcard : ((seat g).hand.val[i.val]!).val = ((seat g).hand.val.map UScalar.val)[i.val]! := by
    rw [getElem!_pos (seat g).hand.val i.val hic, getElem!_pos ((seat g).hand.val.map UScalar.val) i.val him, List.getElem_map]
  cases hp : g.actor <;> have hap := ha.symm.trans hp
  all_goals
    simp only [TwoDeck.abstract, DeploymentState.deploy]
    congr 1
    all_goals try simp only [hp, hap]
    funext p
    cases p <;>
      simp [TwoDeck.seat, TwoDeck.atPlayer, TwoDeck.player, seat, OpeningRound.get,
        actorFin, actorIndex, hp, hap, Array.set_val_eq, hh, hb, hn,
        DeploymentState.deploySeat, abstract_tapped, entry, TwoDeck.permanent,
        List.eraseIdx_map, card_at, card_default, hcard]

theorem opening_budget {decks g} (h : OpeningInvariant.Inv decks g) :
    DeploymentState.Budget (TwoDeck.abstract g) := by
  have h0 := h.seats 0
  have h1 := h.seats 1
  have hb0 := h0.board
  have hg0 := h0.graveyard
  have hb1 := h1.board
  have hg1 := h1.graveyard
  simp [OpeningRound.get] at hb0 hg0 hb1 hg1
  unfold DeploymentState.Budget DeploymentState.used
  simp [TwoDeck.abstract, TwoDeck.seat, TwoDeck.atPlayer, OpeningRound.get,
    h.nextId, hb0, hg0, hb1, hg1]

theorem from_opening {decks g} (h : OpeningInvariant.Inv decks g) :
    Inv (fun p => deckWhite (decks (finPlayer p))) g := by
  refine ⟨OpeningInvariant.valid h, opening_budget h, ?_⟩
  apply (AdvancedClock.abstract_clock g).mpr
  refine ⟨AdvancedClock.initial g ?_, h.first_snapshot⟩
  intro p
  cases p
  · simpa [AdvancedResolve.seatAt, TwoDeck.atPlayer, TwoDeck.player, OpeningRound.get] using (h.seats 0).life
  · simpa [AdvancedResolve.seatAt, TwoDeck.atPlayer, TwoDeck.player, OpeningRound.get] using (h.seats 1).life

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Inv (fun p => deckWhite (get decks (finPlayer p))) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact from_opening h

theorem domain {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none) : Domain g := by
  have sv : TwoDeck.seatValid (decks (TwoDeck.player g.actor)) (TwoDeck.seat (seat g)) := by
    simpa [TwoDeck.abstract] using h.valid.1 (TwoDeck.player g.actor)
  have har : g.actor = g.active := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h14,_,_,_,_,_,_,_⟩
    have he := (h14 (by rcases hp with hp | hp <;> simp [TwoDeck.abstract, TwoDeck.phase, hp])
      (by rcases hp with hp | hp <;> simp [TwoDeck.abstract, TwoDeck.phase, hp])).2
    have he' : TwoDeck.player g.actor = TwoDeck.player g.active := by
      rcases hp with hp | hp <;> simpa [TwoDeck.abstract, TwoDeck.phase, hp] using he
    cases ha : g.actor <;> cases hb : g.active <;> simp_all [TwoDeck.player]
  refine ⟨hp, ho, har, ?_, ?_, ?_, ?_⟩
  · simpa [TwoDeck.seat] using sv.2.2.1
  · intro c hc
    exact DeploymentState.hand_supported sv (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · simpa [TwoDeck.seat] using sv.2.2.2.2.2.1
  · intro p hp
    have he := sv.2.2.2.2.2.2 (TwoDeck.permanent p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact he.1

theorem id_capacity {decks g} (h : Inv decks g) (ha : g.actor = g.active)
    (i : Usize) (hi : i.val < (seat g).hand.length) : g.next_id.val < 80 := by
  apply DeploymentState.capacity h.valid h.budget
  simpa [TwoDeck.abstract, TwoDeck.seat, ← ha] using hi

theorem preserves {decks g} (h : Inv decks g) (d : Domain g)
    (i : Usize) (land : Bool) (ids : List Nat) (g' : Game)
    (hi : i.val < (seat g).hand.length) (he : Effect g i land ids g') : Inv decks g' := by
  have hab := abstract_effect g i land ids g' d.actor hi he
  constructor
  · rw [hab]
    apply DeploymentState.valid_preserved h.valid h.budget
    · rcases d.phase with hp | hp <;> simp [TwoDeck.abstract, TwoDeck.phase, hp]
    · simp [TwoDeck.abstract, d.outcome]
    · simpa [TwoDeck.abstract, TwoDeck.seat, ← d.actor] using hi
  · rw [hab]
    exact DeploymentState.budget_preserved _ _ _ _ h.budget
  · rw [hab]
    exact DeploymentState.clock_preserved _ _ _ _ h.clock

theorem play_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (i : Usize) (hi : i.val < (seat g).hand.length)
    (hl : (seat g).hand.val[i.val]!.val = 0 ∨ (seat g).hand.val[i.val]!.val = 7 ∨ (seat g).hand.val[i.val]!.val = 19)
    (hland : g.land_played = false) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧
      Inv decks r.2 ∧ Effect g i true [] r.2 ⦄ := by
  have d := domain h hp ho
  apply WP.spec_mono (play_land g d i (id_capacity h d.actor i hi) hi hl hland)
  rintro ⟨result, g'⟩ ⟨hr, he⟩
  exact ⟨hr, preserves h d i true [] g' hi he, he⟩

theorem cast_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (i : Usize) (hi : i.val < (seat g).hand.length)
    (hl : ¬((seat g).hand.val[i.val]!.val = 0 ∨ (seat g).hand.val[i.val]!.val = 7 ∨ (seat g).hand.val[i.val]!.val = 19))
    (hm : Mana.Payable (seat g).board.val (seat g).hand.val[i.val]!) :
    Game.apply g g.actor (.Cast i) ⦃ r => r.1 = .Ok () ∧
      Inv decks r.2 ∧ ∃ ids,
        Mana.paymentSpec (seat g).board.val (seat g).hand.val[i.val]! = some ids ∧
        Effect g i false ids r.2 ⦄ := by
  have d := domain h hp ho
  apply WP.spec_mono (cast_creature g d i (id_capacity h d.actor i hi) hi hl hm)
  rintro ⟨result, g'⟩ ⟨hr, ids, hpay, he⟩
  exact ⟨hr, preserves h d i false ids g' hi he, ids, hpay, he⟩

set_option maxHeartbeats 1000000 in
theorem deck_color (white : mtg_engine.cards.Deck) (c : cards.Card) (hc : c.val ∈ TwoDeck.deck white) :
    (Mana.facts c).color = TwoDeck.deckColor white := by
  have hbound := DeploymentState.deck_supported white c.val hc
  have hfinite : ∀ i : Fin 34, i.val ∈ TwoDeck.deck white →
      (cards.CATALOG.val[i.val]!).color = (TwoDeck.deckColor white) := by
    cases white <;> intro i <;> fin_cases i <;> simp [TwoDeck.deck, TwoDeck.deckColor, cards.CATALOG, List.range_succ]
  exact hfinite ⟨c.val, hbound⟩ hc

theorem seat_monocolor (white : mtg_engine.cards.Deck) (s : Seat) (h : TwoDeck.seatValid white (TwoDeck.seat s)) :
    ManaChoices.Monocolor s.board.val (TwoDeck.deckColor white) := by
  intro p hp _
  apply deck_color white p.card
  apply h.1.mem_iff.mp
  simp only [TwoDeck.allCards, TwoDeck.seat, List.mem_append]
  repeat apply Or.inr
  exact List.mem_map.mpr ⟨TwoDeck.permanent p, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩

theorem monocolor {decks g} (h : Inv decks g) :
    ManaChoices.Monocolor (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val
      (TwoDeck.deckColor (decks (TwoDeck.player g.active))) := by
  apply seat_monocolor
  exact h.valid.1 (TwoDeck.player g.active)

theorem choices_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (c : cards.Card) (hc : c ∈ (seat g).hand.val) :
    Game.legacy_payment g c ⦃ r => ManaChoices.ChoiceEquivalence g c
      (TwoDeck.deckColor (decks (TwoDeck.player g.active))) r ⦄ := by
  have d := domain h hp ho
  apply ManaChoices.payment_choice_refines g c (d.hand_cards c hc)
  · simpa [← d.actor] using d.board_bound
  · simpa [← d.actor] using d.board_cards
  · exact monocolor h

end DeploymentInvariant
