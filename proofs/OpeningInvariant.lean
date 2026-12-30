import OpeningTransition

open Aeneas Aeneas.Std mtg_engine

namespace OpeningInvariant
open Opening OpeningRound OpeningTransition Mulligan

structure SeatInv (deck : cards.Deck) (s : Seat) (m b : U8) : Prop where
  life : s.life.val = 20
  graveyard : s.graveyard.val = []
  board : s.board.val = []
  cards : (s.hand.val ++ s.library.val).Perm (Foundation.deckList deck)
  balance : s.hand.length + m.val = 7 + b.val
  bottom_le : b.val ≤ m.val
  count_le : m.val ≤ 7

theorem deck_length (d : cards.Deck) : (Foundation.deckList d).length = 40 := by
  cases d <;> decide +kernel

theorem SeatInv.total {d s m b} (h : SeatInv d s m b) : s.hand.length + s.library.length = 40 := by
  have hh := h.cards.length_eq
  simpa [deck_length] using hh

theorem SeatInv.hand_bound {d s m b} (h : SeatInv d s m b) : s.hand.length ≤ 7 := by
  have := h.balance; have := h.bottom_le; omega

theorem SeatInv.initial {d s} (h : SeatOpening d s) : SeatInv d s 0#u8 0#u8 := by
  rcases h with ⟨hl, hh, _, hg, hb, hp⟩
  exact ⟨hl, hg, hb, hp, by simpa using hh, by decide, by decide⟩

theorem SeatInv.resolved {d s k m b s' k' m' b' decl}
    (h : SeatInv d s m b)
    (hlimit : decl = some .Mulligan → m.val < 7)
    (hr : Resolved decl s k m b s' k' m' b') : SeatInv d s' m' b' := by
  unfold Resolved at hr
  split_ifs at hr with hd
  · rcases hr with ⟨⟨hl, hg, hb, hh, _, hp⟩, _, hm, hbot⟩
    refine ⟨by simpa [hl] using h.life, by simpa [hg] using h.graveyard,
      by simpa [hb] using h.board, hp.trans h.cards, ?_, ?_, ?_⟩
    · simp [hh, hbot, Nat.add_comm]
    · simp [hbot]
    · have := hlimit hd; omega
  · rcases hr with ⟨rfl, _, rfl, rfl⟩
    exact h

structure Base (decks : Fin 2 → cards.Deck) (g : Game) : Prop where
  seats : ∀ p, SeatInv (decks p) (OpeningRound.get g.seats p) (OpeningRound.get g.mulligans p) (OpeningRound.get g.bottom p)
  active : g.active = .One
  turn : g.turn.val = 1
  nextId : g.next_id.val = 0
  land : g.land_played = false
  combat : g.combat.val = []
  outcome : g.outcome = none
  kept : ∀ p, OpeningRound.get g.kept p = true → (OpeningRound.get g.bottom p).val = 0 ∧ OpeningRound.get g.declarations p = none
  declarations : ∀ p, OpeningRound.get g.declarations p = some .Mulligan → (OpeningRound.get g.mulligans p).val < 7
  first_snapshot : g.first_damage_step = true → g.early_participants.val ≠ []
  stack : g.stack.val = []
  mana : ∀ p : TwoDeck.Player, (TwoDeck.atPlayer g.mana p).amounts.val = List.replicate 6 0#u16
  priority : g.priority = ⟨g.active, g.active, false⟩
  triggers_empty : g.triggers.pending.val = []

def Stage (g : Game) : Prop :=
  match g.phase with
  | .Mulligan => (∀ p, (OpeningRound.get g.bottom p).val = 0) ∧ pending g = some (actorIndex g.actor)
  | .Bottom => (∀ p, OpeningRound.get g.declarations p = none) ∧ 0 < (OpeningRound.get g.bottom (actorFin g.actor)).val
  | .Main1 => (∀ p, OpeningRound.get g.kept p = true ∧ (OpeningRound.get g.bottom p).val = 0 ∧ OpeningRound.get g.declarations p = none) ∧ g.actor = g.active
  | _ => False

structure Inv (decks : Fin 2 → cards.Deck) (g : Game) : Prop extends Base decks g where
  stage : Stage g
  point : g.priority_point = (match g.phase with | .Main1 => some .Upkeep | _ => none)

/-- The extra declaration bound is part of the inductive invariant, not a fresh
    assumption about each action. All counters begin at zero. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Inv (OpeningRound.get decks) g ⦄ := by
  unfold Game.new
  simp only [interaction.ManaPool.empty, interaction.PriorityWindow.new, triggers.Batch.new, bind_ok]
  step
  step
  step
  step
  subst d d1
  have h0 := SeatInv.initial s_post
  have h1 := SeatInv.initial s1_post
  constructor
  · constructor
    · intro p; fin_cases p <;> simpa [OpeningRound.get, Array.make, Array.repeat] using (by assumption)
    all_goals simp [OpeningRound.get, TwoDeck.atPlayer, Array.make, Array.repeat, alloc.vec.Vec.new]
  · simp [Stage, pending, first, actorIndex, OpeningRound.get, Array.make, Array.repeat]
  · rfl

theorem pending_actor (g : Game) (hp : pending g = some (actorIndex g.actor)) :
    OpeningRound.get g.kept (actorFin g.actor) = false ∧
      OpeningRound.get g.declarations (actorFin g.actor) = none := by
  cases ha : g.actor <;>
    simp [pending, first, actorIndex, ha] at hp
  all_goals
    try split_ifs at hp
    all_goals simp_all [OpeningRound.get, actorFin, actorIndex]

theorem advance_inv {decks g} (h : Base decks g)
    (hd : ∀ p, OpeningRound.get g.declarations p = none) (hw : g.priority_point = none) : Inv decks (advanceGame g) := by
  unfold advanceGame
  split_ifs
  all_goals
    constructor
    · exact ⟨h.seats, h.active, h.turn, h.nextId, h.land, h.combat, h.outcome, h.kept, h.declarations, h.first_snapshot, h.stack, h.mana, by simp [h.priority], h.triggers_empty⟩
    · simp [Stage, actorFin, actorIndex, OpeningRound.get, pending, first] at hd ⊢
      all_goals simp_all
    · simp [hw]

theorem SeatInv.bottom {d s m b} (h : SeatInv d s m b) (index : Usize)
    (hand library : alloc.vec.Vec cards.Card) (b' : U8)
    (hi : index.val < s.hand.length) (hpos : 0 < b.val)
    (hh : hand.val = s.hand.val.eraseIdx index.val)
    (hl : library.val = s.library.val.insertIdx (m.val - b.val) s.hand.val[index.val]!)
    (hb : b'.val + 1 = b.val) : SeatInv d { s with hand, library } m b' := by
  have htotal := h.total
  have hhand := h.hand_bound
  have hcount := h.count_le
  have hbottom := h.bottom_le
  have hbalance := h.balance
  have hoffset : m.val - b.val ≤ s.library.val.length := by scalar_tac
  refine ⟨h.life, h.graveyard, h.board, ?_, ?_, by omega, hcount⟩
  · simp only [hh, hl]
    have hp := List.perm_insertIdx s.hand.val[index.val]! s.library.val hoffset
    have he := List.getElem_cons_eraseIdx_perm (show index.val < s.hand.val.length from hi)
    have he' : (s.hand.val[index.val]! :: s.hand.val.eraseIdx index.val).Perm s.hand.val := by
      simpa [show index.val < s.hand.val.length from hi] using he
    exact ((List.Perm.append_left _ hp).trans
      (List.perm_middle.trans (List.Perm.append_right _ he'))).trans h.cards
  · have hlen : hand.length = s.hand.length - 1 := by
      change hand.val.length = s.hand.val.length - 1
      rw [hh, List.length_eraseIdx_of_lt hi]
    dsimp only
    omega

@[simp] theorem get_set_actor {α} (a : Array α 2#usize) (actor : Player) (x : α) (p : Fin 2) :
    OpeningRound.get (a.set (actorIndex actor) x) p =
      if p = actorFin actor then x else OpeningRound.get a p := by
  cases actor <;> fin_cases p <;>
    simp [OpeningRound.get, actorFin, actorIndex, Array.set_val_eq]

theorem bottom_effect_preserves {decks g index g'} (h : Inv decks g)
    (hp : g.phase = .Bottom) (hi : index.val < (OpeningRound.get g.seats (actorFin g.actor)).hand.length)
    (he : BottomEffect g index g') : Inv decks g' := by
  have hstage := h.stage
  simp only [Stage, hp] at hstage
  rcases hstage with ⟨hd, hpos⟩
  rcases he with ⟨hand, library, b', hh, hl, hb, rfl⟩
  apply advance_inv
  · constructor
    · intro p
      by_cases heq : p = actorFin g.actor
      · subst p
        simp only [get_set_actor, ↓reduceIte]
        exact (h.seats _).bottom index hand library b' hi hpos hh hl hb
      · simpa only [get_set_actor, heq, ↓reduceIte] using h.seats p
    · exact h.active
    · exact h.turn
    · exact h.nextId
    · exact h.land
    · exact h.combat
    · exact h.outcome
    · intro p hk
      by_cases heq : p = actorFin g.actor
      · subst p
        have hx := (h.kept _ hk).1
        omega
      · simpa only [get_set_actor, heq, ↓reduceIte] using h.kept p hk
    · exact h.declarations
    · exact h.first_snapshot
    · exact h.stack
    · exact h.mana
    · exact h.priority
    · exact h.triggers_empty
  · exact hd
  · simpa [hp] using h.point

theorem declared_base {decks g} (h : Inv decks g) (hp : g.phase = .Mulligan) (m : Bool)
    (hlegal : m = true → (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7) :
    Base decks (declared g m) := by
  have hstage := h.stage
  simp only [Stage, hp] at hstage
  have ha := pending_actor g hstage.2
  constructor
  · exact h.seats
  · exact h.active
  · exact h.turn
  · exact h.nextId
  · exact h.land
  · exact h.combat
  · exact h.outcome
  · intro p hk
    by_cases heq : p = actorFin g.actor
    · subst p
      change OpeningRound.get g.kept (actorFin g.actor) = true at hk
      rw [ha.1] at hk
      contradiction
    · have hh := h.kept p hk
      simpa only [declared, get_set_actor, heq, ↓reduceIte] using hh
  · intro p hd
    by_cases heq : p = actorFin g.actor
    · subst p
      simp only [declared, get_set_actor, ↓reduceIte] at hd
      cases hm : m
      · simp [hm] at hd
      · exact hlegal hm
    · simp only [declared, get_set_actor, heq, ↓reduceIte] at hd
      exact h.declarations p hd
  · exact h.first_snapshot
  · exact h.stack
  · exact h.mana
  · exact h.priority
  · exact h.triggers_empty

theorem pending_index (g : Game) (i : Usize) (h : pending g = some i) : i = 0#usize ∨ i = 1#usize := by
  unfold pending first at h
  split_ifs at h <;> simp_all

theorem declaration_effect_preserves {decks g m g'} (h : Inv decks g)
    (hp : g.phase = .Mulligan)
    (hlegal : m = true → (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7)
    (he : DeclarationEffect g m g') : Inv decks g' := by
  have hb := declared_base h hp m hlegal
  have hstage := h.stage
  simp only [Stage, hp] at hstage
  unfold DeclarationEffect at he
  cases hn : pending (declared g m) with
  | none =>
    simp only [hn] at he
    rcases he with ⟨ss, rr, kk, mm, bb, hr, rfl⟩
    apply advance_inv
    · constructor
      · intro p
        exact (h.seats p).resolved (hb.declarations p) (hr p)
      · exact h.active
      · exact h.turn
      · exact h.nextId
      · exact h.land
      · exact h.combat
      · exact h.outcome
      · intro p hk
        have hres := hr p
        unfold Resolved at hres
        split_ifs at hres with hd
        · have hold : OpeningRound.get g.kept p = true := by rw [← hres.2.1]; exact hk
          have hnone := (hb.kept p hold).2
          simp [hnone] at hd
        · rcases hres with ⟨_, _, _, hbot⟩
          refine ⟨?_, ?_⟩
          · simpa only [hbot] using hstage.1 p
          · fin_cases p <;> simp [OpeningRound.get, Array.repeat]
      · simp [OpeningRound.get, Array.repeat]
      · exact h.first_snapshot
      · exact h.stack
      · exact h.mana
      · exact h.priority
      · exact h.triggers_empty
    · simp [OpeningRound.get, Array.repeat]
    · simpa [declared, hp] using h.point
  | some i =>
    simp only [hn] at he
    subst g'
    constructor
    · exact ⟨hb.seats, hb.active, hb.turn, hb.nextId, hb.land, hb.combat,
        hb.outcome, hb.kept, hb.declarations, hb.first_snapshot, hb.stack, hb.mana, hb.priority, hb.triggers_empty⟩
    · simp only [Stage, declared, hp]
      refine ⟨hstage.1, ?_⟩
      have hi := pending_index (declared g m) i hn
      rcases hi with rfl | rfl <;>
        simpa [pending, declared, actorIndex] using hn
    · simpa [declared, hp] using h.point

theorem declaration_preserves {decks g} (h : Inv decks g) (hp : g.phase = .Mulligan) (m : Bool)
    (hlegal : m = true → (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ Inv decks r.2 ∧ DeclarationEffect g m r.2 ⦄ := by
  have hb := declared_base h hp m hlegal
  apply WP.spec_mono (declaration_spec g m hp h.outcome (by simpa [hp] using h.point) (by simpa using hlegal)
    (fun p => (h.seats p).total) hb.declarations h.triggers_empty)
  rintro ⟨result, g'⟩ ⟨hr, he⟩
  exact ⟨hr, declaration_effect_preserves h hp hlegal he, he⟩

theorem bottom_preserves {decks g} (h : Inv decks g) (hp : g.phase = .Bottom) (index : Usize)
    (hi : index.val < (OpeningRound.get g.seats (actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r =>
      r.1 = .Ok () ∧ Inv decks r.2 ∧ BottomEffect g index r.2 ⦄ := by
  have hs := h.seats (actorFin g.actor)
  have hstage := h.stage
  simp only [Stage, hp] at hstage
  apply WP.spec_mono (bottom_spec g index hp h.outcome (by simpa [hp] using h.point) hs.hand_bound hi hs.total
    hs.count_le ⟨hstage.2, hs.bottom_le⟩ h.triggers_empty)
  rintro ⟨result, g'⟩ ⟨hr, he⟩
  exact ⟨hr, bottom_effect_preserves h hp hi he, he⟩

def finPlayer : TwoDeck.Player → Fin 2 | .one => 0 | .two => 1

theorem SeatInv.valid {d s m b} (h : SeatInv d s m b) :
    TwoDeck.seatValid (deckWhite d) (TwoDeck.seat s) := by
  have hd : (Foundation.deckList d).map (·.val) = TwoDeck.deck (deckWhite d) := by
    cases d <;> simp [Foundation.deckList, TwoDeck.deck, deckWhite, List.range_succ]
  unfold TwoDeck.seatValid TwoDeck.allCards TwoDeck.seat
  simp only [h.graveyard, h.board, List.map_nil, List.append_nil, List.length_map, h.life]
  refine ⟨?_, by decide, ?_, ?_, by decide, by decide, by simp⟩
  · rw [← List.map_append, ← hd]
    exact h.cards.map _
  · have := h.hand_bound; change s.hand.length ≤ 40; omega
  · have := h.total; change s.library.length ≤ 40; omega

theorem valid {decks g} (h : Inv decks g) :
    TwoDeck.Valid (fun p => deckWhite (decks (finPlayer p))) (TwoDeck.abstract g) := by
  have hs0 := (h.seats 0).valid
  have hs1 := (h.seats 1).valid
  rcases h.seats 0 with ⟨hl0, hg0, hb0, _, he0, hbl0, hc0⟩
  rcases h.seats 1 with ⟨hl1, hg1, hb1, _, he1, hbl1, hc1⟩
  have hk := h.kept
  have hstage := h.stage
  have ha : g.phase = .Mulligan →
      OpeningRound.get g.kept (actorFin g.actor) = false ∧
      OpeningRound.get g.declarations (actorFin g.actor) = none := by
    intro hp
    apply pending_actor
    have hh := hstage
    simp only [Stage, hp] at hh
    exact hh.2
  simp [OpeningRound.get] at hl0 hl1 hg0 hg1 hb0 hb1
  have hrng : g.rng.val < 18446744073709551616 := g.rng.hBounds
  cases hp : g.phase <;>
    simp [Stage, hp] at hstage
  all_goals
    simp [TwoDeck.Valid, TwoDeck.abstract, TwoDeck.atPlayer, TwoDeck.boardIds,
      TwoDeck.player, TwoDeck.phase, TwoDeck.seat, finPlayer, OpeningRound.get,
      h.active, h.turn, h.nextId, h.land, h.combat, h.outcome, h.stack, h.priority, hp,
      hl0, hl1, hg0, hg1, hb0, hb1, hrng] at hs0 hs1 hk he0 he1 hbl0 hbl1 hc0 hc1 ⊢
    cases hact : g.actor <;>
      simp_all [OpeningRound.get, actorFin, actorIndex, TwoDeck.player, TwoDeck.atPlayer, h.active]

end OpeningInvariant
