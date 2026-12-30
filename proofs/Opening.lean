import Foundation
import ShuffleBits

open Aeneas Aeneas.Std
open mtg_engine

namespace Opening
open ShuffleBits

@[simp] theorem u64_val (b : BitVec 64) : (⟨b⟩ : U64).val = b.toNat := rfl

theorem random_refines (s : U64) :
    random s = .ok (⟨mix (next s.bv)⟩, ⟨next s.bv⟩) := by
  simp only [random, lift, bind_ok]
  have shift (x : U64) (n : I32) (hn : 0 ≤ n.val ∧ n.val < 64) :
      x >>> n = .ok ⟨x.bv >>> n.toNat⟩ := by
    change UScalar.shiftRight_IScalar x n = _
    simp only [UScalar.shiftRight_IScalar, hn.1, ↓reduceIte, UScalar.shiftRight]
    have hb : n.toNat < UScalarTy.U64.numBits := by
      change n.val.toNat < 64
      omega
    simp only [hb, ↓reduceIte]
    rfl
  rw [shift _ 30#i32 (by decide +kernel)]
  simp only [bind_ok]
  rw [shift _ 27#i32 (by decide +kernel)]
  simp only [bind_ok]
  rw [shift _ 31#i32 (by decide +kernel)]
  simp only [bind_ok]
  rfl

/-- The first accepted output, with at most one rejected output for thresholds
    used by the two 40-card decks. The returned state records every PRNG call. -/
def sample (s t : U64) : U64 × U64 :=
  let s1 : U64 := ⟨next s.bv⟩
  let r1 : U64 := ⟨mix s1.bv⟩
  if t.val ≤ r1.val then (s1, r1)
  else (⟨next s1.bv⟩, ⟨mix (next s1.bv)⟩)

theorem sample_accepted (s t : U64) (ht : t.val ≤ 40) :
    t.val ≤ (sample s t).2.val := by
  dsimp only [sample]
  split
  · assumption
  · rename_i h
    have hsmall : (mix (next s.bv)).toNat < 40 := by
      change ¬t.val ≤ (mix (next s.bv)).toNat at h
      omega
    have := no_consecutive_small (next s.bv) hsmall
    change t.val ≤ (mix (next (next s.bv))).toNat
    omega

theorem rejection_refines (s t : U64) (ht : t.val ≤ 40) :
    shuffle_loop0_loop0 s t = .ok (sample s t) := by
  unfold shuffle_loop0_loop0
  rw [loop]
  simp only [shuffle_loop0_loop0.body, random_refines, bind_ok]
  by_cases h : t.val ≤ (mix (next s.bv)).toNat
  · simp [sample, h]
  · have hsmall : (mix (next s.bv)).toNat < 40 := by omega
    have hh := no_consecutive_small (next s.bv) hsmall
    have hnext : t.val ≤ (mix (next (next s.bv))).toNat := by omega
    simp [sample, h]
    rw [loop]
    simp [shuffle_loop0_loop0.body, random_refines, hnext]

@[step] theorem rejection_spec (s t : U64) (ht : t.val ≤ 40) :
    shuffle_loop0_loop0 s t ⦃ r => r = sample s t ∧ t.val ≤ r.2.val ⦄ := by
  rw [rejection_refines s t ht]
  simp [sample_accepted s t ht]

theorem swap_perm (pile : Slice cards.Card) (a b : Usize)
    (ha : a.val < pile.length) (hb : b.val < pile.length) :
    core.slice.Slice.swap pile a b ⦃ p => p.val.Perm pile.val ⦄ := by
  unfold core.slice.Slice.swap
  step
  step
  step
  step
  subst_vars
  simpa only [Slice.set_val_eq] using List.set_set_perm ha hb

theorem shuffle_body_spec (pile : Slice cards.Card) (rng : U64) (i : Usize)
    (hi : i.val ≤ pile.length) (hlen : pile.length ≤ 40) (hpos : 1 < i.val) :
    shuffle_loop0.body pile rng i ⦃ r =>
      ∃ pile' rng' i', r = .cont (pile', rng', i') ∧
        pile'.val.Perm pile.val ∧ i'.val + 1 = i.val ⦄ := by
  unfold shuffle_loop0.body
  have hc : i > 1#usize := by scalar_tac
  simp only [hc, ↓reduceIte]
  step
  step
  step with UScalar.cast_inBounds_spec
  step
  step
  step
  step
  step with UScalar.cast_inBounds_spec
  step with swap_perm
  all_goals first | scalar_tac | (refine ⟨_, _, _, rfl, ?_, ?_⟩ <;> first | assumption | omega)

/-- Total shuffle correctness for any pile of at most 40 cards and every seed.
    No loop-termination or randomness hypothesis is assumed. -/
@[step] theorem shuffle_spec (pile : Slice cards.Card) (rng : U64) (hlen : pile.length ≤ 40) :
    shuffle pile rng ⦃ r => r.1.val.Perm pile.val ⦄ := by
  unfold shuffle shuffle_loop0
  apply loop.spec_decr_nat
    (fun x => x.2.2.val)
    (fun x => x.1.val.Perm pile.val ∧ x.2.2.val ≤ x.1.length)
  · rintro ⟨p, s, i⟩ ⟨hp, hi⟩
    dsimp only at hp hi
    have hpLen : p.length = pile.length := hp.length_eq
    by_cases h : 1 < i.val
    · apply WP.spec_mono (shuffle_body_spec p s i hi (by omega) h)
      rintro r ⟨p', s', i', rfl, hperm, hstep⟩
      dsimp only
      refine ⟨⟨hperm.trans hp, ?_⟩, ?_⟩
      · have : p'.length = p.length := hperm.length_eq
        omega
      · omega
    · have hc : ¬ i > 1#usize := by scalar_tac
      simp [shuffle_loop0.body, hc, hp]
  · exact ⟨List.Perm.refl _, by simp⟩

@[step] theorem remove_last_loop_spec (pile : alloc.vec.Vec cards.Card) (i : Usize)
    (hi : i.val + 1 = pile.length) (hlen : pile.length ≤ 40) :
    remove_card_loop pile i ⦃ p => p = pile ⦄ := by
  unfold remove_card_loop
  rw [loop]
  unfold remove_card_loop.body
  step
  have hc : ¬ r.val < pile.val.length := by scalar_tac
  simp [hc]

@[step] theorem remove_last_spec (pile : alloc.vec.Vec cards.Card) (i : Usize)
    (hi : i.val + 1 = pile.length) (hlen : pile.length ≤ 40) :
    remove_card pile i ⦃ r => r.1 = pile.val[i.val]! ∧
      r.2.val = pile.val.take i.val ⦄ := by
  unfold remove_card
  step
  step
  step
  step
  · rfl
  · subst pile1
    have heq : i1.val = i.val := by scalar_tac
    constructor
    · have hlt : i.val < pile.val.length := by scalar_tac
      simpa [hlt] using card_post
    · rw [pile2_post, heq]
      have hle : i.val ≤ pile.val.length := by scalar_tac
      simp [List.resize, Nat.sub_eq_zero_of_le hle]

@[step] theorem pop_spec (pile : alloc.vec.Vec cards.Card)
    (hpos : 0 < pile.length) (hlen : pile.length ≤ 40) :
    pop_card pile ⦃ r => ∃ c, r.1 = some c ∧ r.2.val ++ [c] = pile.val ⦄ := by
  unfold pop_card
  step
  have hn : pile.length ≠ 0 := by omega
  simp only [b_post, hn, ↓reduceIte]
  step
  step
  refine ⟨c, rfl, ?_⟩
  have hlt : last.val < pile.val.length := by scalar_tac
  have heq : last.val + 1 = pile.val.length := by scalar_tac
  simp [c_post1, c_post, hlt, List.take_append_getElem, heq]

@[step] theorem draw_seven_spec (library : alloc.vec.Vec cards.Card)
    (hmin : 7 ≤ library.length) (hmax : library.length ≤ 40) :
    draw_seven library ⦃ r => r.1.length = 7 ∧
      r.2.val ++ r.1.val.reverse = library.val ⦄ := by
  unfold draw_seven draw_seven_loop
  apply loop.spec_decr_nat
    (fun x => 7 - x.2.2.toNat)
    (fun x => 0 ≤ x.2.2.val ∧ x.2.2.val ≤ 7 ∧
      x.2.1.length = x.2.2.toNat ∧
      x.1.val ++ x.2.1.val.reverse = library.val)
  · rintro ⟨lib, hand, i⟩ ⟨h0, hi, hh, heq⟩
    dsimp only at h0 hi hh heq
    have hl := congrArg List.length heq
    simp only [List.length_append, List.length_reverse] at hl
    unfold draw_seven_loop.body
    by_cases hc : i < 7#i32
    · simp only [hc, ↓reduceIte]
      have hp : 0 < lib.length := by scalar_tac
      have hm : lib.length ≤ 40 := by scalar_tac
      step
      subst o
      simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
      step
      step
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · have : hand1.length = hand.length + 1 := by
          change hand1.val.length = hand.val.length + 1
          simp [hand1_post]
        scalar_tac
      · simpa only [hand1_post, List.reverse_append, List.reverse_singleton,
          ← List.append_assoc, o_post1] using heq
    · simp only [hc, ↓reduceIte, WP.spec_ok]
      have hn : i.toNat = 7 := by scalar_tac
      exact ⟨by omega, heq⟩
  · simp

@[step] theorem deck_spec (d : cards.Deck) :
    cards.Deck.cards d ⦃ v => v.val = Foundation.deckList d ∧ v.length = 40 ⦄ := by
  obtain ⟨v, hv, hl⟩ := Foundation.deck_refines d
  rw [hv]
  simp only [WP.spec_ok]
  refine ⟨hl, ?_⟩
  change v.val.length = 40
  rw [hl]
  cases d <;> decide +kernel

/-- Seat-level opening relation; the ordered draw equality is proved separately. -/
def SeatOpening (d : cards.Deck) (s : Seat) : Prop :=
  s.life.val = 20 ∧ s.hand.length = 7 ∧ s.library.length = 33 ∧
  s.graveyard.val = [] ∧ s.board.val = [] ∧
  (s.hand.val ++ s.library.val).Perm (Foundation.deckList d)

@[step] theorem seat_new_spec (d : cards.Deck) (rng : U64) :
    Seat.new d rng ⦃ r => SeatOpening d r.1 ⦄ := by
  unfold Seat.new
  step
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok]
  step
  · change library.length ≤ 40
    omega
  · have hr : r.val.length = 40 := by
      have hp := r_post.length_eq
      change r.val.length = library.length at hp
      omega
    step
    all_goals try (change 7 ≤ r.val.length; omega)
    all_goals try (change r.val.length ≤ 40; omega)
    unfold SeatOpening
    refine ⟨rfl, hand_post, ?_, rfl, rfl, ?_⟩
    · have hp := congrArg List.length hand_post1
      simp only [List.length_append, List.length_reverse] at hp
      change library2.val.length + hand.val.length = r.val.length at hp
      change library2.val.length = 33
      change hand.val.length = 7 at hand_post
      omega
    · change library2.val ++ hand.val.reverse = r.val at hand_post1
      change r.val.Perm library.val at r_post
      rw [library_post] at r_post
      apply List.Perm.trans _ r_post
      rw [← hand_post1]
      exact (List.perm_append_comm).trans
        (List.Perm.append_left _ (List.reverse_perm _).symm)

def deckWhite (d : cards.Deck) : cards.Deck := d

theorem seat_opening_valid (d : cards.Deck) (s : Seat) (h : SeatOpening d s) :
    TwoDeck.seatValid (deckWhite d) (TwoDeck.seat s) := by
  rcases h with ⟨hl, hh, hlib, hg, hb, hp⟩
  have hd : (Foundation.deckList d).map (·.val) = TwoDeck.deck (deckWhite d) := by
    cases d <;> simp [Foundation.deckList, TwoDeck.deck, deckWhite, List.range_succ]
  unfold TwoDeck.seatValid TwoDeck.allCards TwoDeck.seat
  simp only [hg, hb, List.map_nil, List.append_nil, List.length_map, hl]
  refine ⟨?_, by decide, ?_, ?_, by decide, by decide, by simp⟩
  · rw [← List.map_append, ← hd]
    exact hp.map _
  · exact hh.le.trans (by decide)
  · exact hlib.le.trans (by decide)

@[simp] theorem forall_player (P : TwoDeck.Player → Prop) :
    (∀ p, P p) ↔ P .one ∧ P .two := by
  constructor
  · intro h; exact ⟨h .one, h .two⟩
  · rintro ⟨h1, h2⟩ p; cases p <;> assumption

/-- Universal initialization through the exported production constructor,
    including mirror matches and every 64-bit seed. -/
theorem game_new_spec (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g =>
      (∀ p, SeatOpening (TwoDeck.atPlayer decks p) (TwoDeck.atPlayer g.seats p)) ∧
      TwoDeck.Valid (fun p => deckWhite (TwoDeck.atPlayer decks p)) (TwoDeck.abstract g) ⦄ := by
  unfold Game.new
  simp only [interaction.ManaPool.empty, interaction.PriorityWindow.new, triggers.Batch.new, bind_ok]
  step
  step
  step
  step
  subst d d1
  constructor
  · simpa [TwoDeck.atPlayer, Array.make] using And.intro s_post s1_post
  · have hs := seat_opening_valid _ _ s_post
    have hs1 := seat_opening_valid _ _ s1_post
    rcases s_post with ⟨sl, sh, _, sg, sb, _⟩
    rcases s1_post with ⟨s1l, s1h, _, s1g, s1b, _⟩
    have hrng : seed2.val < 2^64 := seed2.hBounds
    simp [TwoDeck.Valid, TwoDeck.abstract, TwoDeck.atPlayer, TwoDeck.boardIds,
      TwoDeck.player, TwoDeck.phase, TwoDeck.seat, Array.make, Array.repeat,
      alloc.vec.Vec.new, sl, s1l, sg, s1g, sb, s1b, hrng,
      show s.hand.val.length = 7 from sh, show s1.hand.val.length = 7 from s1h,
      TwoDeck.seat] at hs hs1 ⊢
    exact ⟨hs, hs1, hrng⟩

/-- The actual constructor initializes the new interaction state, before any
mulligan decision. No caller-supplied stack, mana or priority invariant is needed. -/
theorem initial_interaction (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g =>
      g.stack.val = [] ∧ g.priority_point = none ∧
      g.priority.active = .One ∧ g.priority.holder = .One ∧ g.priority.passed = false ∧
      ∀ p : TwoDeck.Player, (TwoDeck.atPlayer g.mana p).amounts.val = List.replicate 6 0#u16 ⦄ := by
  unfold Game.new
  simp only [interaction.ManaPool.empty, interaction.PriorityWindow.new, triggers.Batch.new, bind_ok]
  step
  step
  step
  step
  subst d d1
  simp [alloc.vec.Vec.new, TwoDeck.atPlayer, Array.repeat, Array.make]

end Opening
