import OpeningAPI
import ShuffleExact

open Aeneas Aeneas.Std mtg_engine
namespace OpeningExact
open Opening OpeningActions OpeningRound OpeningTransition OpeningInvariant Mulligan

/-- Ordered library, ordered hand, and state after drawing from the library end. -/
def deal (shuffled : List cards.Card × U64) : List cards.Card × List cards.Card × U64 :=
  (shuffled.1.take (shuffled.1.length - 7),
    (shuffled.1.drop (shuffled.1.length - 7)).reverse, shuffled.2)

theorem draw_order (xs h l : List cards.Card) (hh : h.length = 7) (he : l ++ h.reverse = xs) :
    l = xs.take (xs.length - 7) ∧ h = (xs.drop (xs.length - 7)).reverse := by
  subst xs
  simp [hh]

theorem seat_exact (d : cards.Deck) (rng : U64) :
    Seat.new d rng ⦃ r =>
      (r.1.library.val, r.1.hand.val, r.2) = deal (ShuffleExact.shuffle (Foundation.deckList d) rng) ⦄ := by
  unfold Seat.new
  step
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok]
  step with ShuffleExact.shuffle_exact
  · change library.length ≤ 40; omega
  · have hr : r.val.length = 40 := by
      have hp := r_post.length_eq
      change r.val.length = library.length at hp
      omega
    step
    all_goals try (change 7 ≤ r.val.length; omega)
    all_goals try (change r.val.length ≤ 40; omega)
    have hd := draw_order r.val hand.val library2.val hand_post hand_post1
    have he := r_post1
    change _ = ShuffleExact.shuffle library.val rng at he
    rw [library_post] at he
    rw [← he]
    simp [deal, hd.1, hd.2]

def InitialExact (seed : U64) (decks : Array cards.Deck 2#usize) (g : Game) : Prop :=
  let first := deal (ShuffleExact.shuffle (Foundation.deckList decks.val[0]) seed)
  let second := deal (ShuffleExact.shuffle (Foundation.deckList decks.val[1]) first.2.2)
  (g.seats.val[0].library.val, g.seats.val[0].hand.val) = (first.1, first.2.1) ∧
  (g.seats.val[1].library.val, g.seats.val[1].hand.val, g.rng) = second

theorem initial_exact (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => InitialExact seed decks g ⦄ := by
  unfold Game.new
  simp only [interaction.ManaPool.empty, interaction.PriorityWindow.new, triggers.Batch.new, bind_ok]
  step
  step with seat_exact
  step
  step with seat_exact
  subst d d1
  simp only [InitialExact, Array.make]
  have he := congrArg (fun x : List cards.Card × List cards.Card × U64 => (x.1, x.2.1)) s_post
  have hr := congrArg (fun x : List cards.Card × List cards.Card × U64 => x.2.2) s_post
  constructor
  · simpa [Array.make] using he
  · simpa [Array.make, ← hr] using s1_post

/-- Exact selected redraw, including unchanged non-card seat fields. -/
def RedrawExact (d : Option MulliganDeclaration) (s : Seat) (rng : U64)
    (s' : Seat) (rng' : U64) : Prop :=
  if d = some .Mulligan then
    s'.life = s.life ∧ s'.graveyard = s.graveyard ∧ s'.board = s.board ∧
      (s'.library.val, s'.hand.val, rng') = deal (ShuffleExact.shuffle (s.library.val ++ s.hand.val) rng)
  else s' = s ∧ rng' = rng

theorem round_body_exact
    (decl : Array (Option MulliganDeclaration) 2#usize) (seats : Array Seat 2#usize)
    (rng : U64) (kept : Array Bool 2#usize) (counts bottom : Array U8 2#usize)
    (j : Usize) (hj : j.val < 2)
    (hs : ((seats.val[j.val]'(by scalar_tac))).hand.length + ((seats.val[j.val]'(by scalar_tac))).library.length = 40)
    (hm : (decl.val[j.val]'(by scalar_tac)) = some .Mulligan → ((counts.val[j.val]'(by scalar_tac))).val < 7) :
    Game.apply_loop0.body decl seats rng kept counts bottom j ⦃ r =>
      ∃ ss rr kk mm bb jj, r = .cont (ss, rr, kk, mm, bb, jj) ∧ jj.val = j.val + 1 ∧
        RedrawExact (decl.val[j.val]'(by scalar_tac)) (seats.val[j.val]'(by scalar_tac)) rng
          (ss.val[j.val]'(by scalar_tac)) rr ∧
        ∀ p : Fin 2, p.val ≠ j.val →
          (ss.val[p.val]'(by scalar_tac)) = (seats.val[p.val]'(by scalar_tac)) ∧
          (kk.val[p.val]'(by scalar_tac)) = (kept.val[p.val]'(by scalar_tac)) ∧
          (mm.val[p.val]'(by scalar_tac)) = (counts.val[p.val]'(by scalar_tac)) ∧
          (bb.val[p.val]'(by scalar_tac)) = (bottom.val[p.val]'(by scalar_tac)) ⦄ := by
  unfold Game.apply_loop0.body
  have hc : j < 2#usize := by scalar_tac
  simp only [hc, ↓reduceIte]
  step
  subst o
  rw [is_mulligan_refines]
  simp only [bind_ok, Bool.decide_coe]
  split_ifs with hd
  · have hcount := hm (of_decide_eq_true hd)
    step
    step
    step
    step
    step
    have hv : v.val.length = 40 := by
      rw [i3_post1, List.length_append, s_post]
      change ((seats.val[j.val]'(by scalar_tac)).hand.val.length + (seats.val[j.val]'(by scalar_tac)).library.val.length) = 40 at hs
      omega
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok]
    step with ShuffleExact.shuffle_exact as ⟨shuffled, rng', hperm, hexact⟩
    · change v.val.length ≤ 40; omega
    · have hsh : shuffled.val.length = 40 := by
        have hh := hperm.length_eq
        change shuffled.val.length = v.val.length at hh
        omega
      step
      all_goals try (change 7 ≤ shuffled.val.length; omega)
      all_goals try (change shuffled.val.length ≤ 40; omega)
      step
      step
      step
      have hd := draw_order shuffled.val v4.val v5.val v4_post v4_post1
      have he : (v5.val, v4.val, rng') = deal (ShuffleExact.shuffle (s.library.val ++ s.hand.val) rng) := by
        change _ = ShuffleExact.shuffle v.val rng at hexact
        rw [← i3_post1, ← hexact]
        simp [deal, hd.1, hd.2]
      refine ⟨_, _, _, _, _, _, rfl, j1_post, ?_, ?_⟩
      · simp_all [RedrawExact, Array.set_val_eq]
      · intro p hp
        simp_all [Array.set_val_eq, Ne.symm hp]
  · step
    step
    refine ⟨_, _, _, _, _, _, rfl, j1_post, ?_, ?_⟩
    · simp_all [RedrawExact, Array.set_val_eq]
    · intro p hp
      simp_all [Array.set_val_eq, Ne.symm hp]

def RoundExact (decl : Array (Option MulliganDeclaration) 2#usize)
    (seats : Array Seat 2#usize) (rng : U64) (seats' : Array Seat 2#usize) (rng' : U64) : Prop :=
  ∃ middle, RedrawExact decl.val[0] seats.val[0] rng seats'.val[0] middle ∧
    RedrawExact decl.val[1] seats.val[1] middle seats'.val[1] rng'

theorem round_exact
    (decl : Array (Option MulliganDeclaration) 2#usize) (seats : Array Seat 2#usize)
    (rng : U64) (kept : Array Bool 2#usize) (counts bottom : Array U8 2#usize)
    (hs : ∀ p, (get seats p).hand.length + (get seats p).library.length = 40)
    (hm : ∀ p, get decl p = some .Mulligan → (get counts p).val < 7) :
    Game.apply_loop0 seats rng kept decl counts bottom 0#usize ⦃ r =>
      RoundExact decl seats rng r.1 r.2.1 ⦄ := by
  unfold Game.apply_loop0
  rw [loop]
  step with round_body_exact decl seats rng kept counts bottom 0#usize (by scalar_tac) (hs 0) (hm 0)
    as ⟨cf, ss, rr, kk, mm, bb, j, hcf, hj, hred, hother⟩
  subst cf
  have hj1 : j = 1#usize := by scalar_tac
  subst j
  simp only [bind_ok]
  rw [loop]
  rcases hother 1 (by decide) with ⟨hs1, _, hm1, _⟩
  simp only [Fin.val_one] at hs1 hm1
  have hsnext : ss.val[1].hand.length + ss.val[1].library.length = 40 := by
    rw [hs1]; exact hs 1
  have hmnext : decl.val[1] = some .Mulligan → mm.val[1].val < 7 := by
    rw [hm1]; exact hm 1
  step with round_body_exact decl ss rr kk mm bb 1#usize (by scalar_tac) hsnext hmnext
    as ⟨cf, ss', rr', kk', mm', bb', j, hcf, hj', hred', hother'⟩
  subst cf
  have hj2 : j = 2#usize := by scalar_tac
  subst j
  simp only
  rw [loop]
  simp only [Game.apply_loop0.body, show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, WP.spec_ok]
  refine ⟨rr, ?_, ?_⟩
  · have hs0 := (hother' 0 (by decide)).1
    simp only [Fin.val_zero] at hs0
    simpa only [hs0] using hred
  · simpa only [hs1] using hred' 

/-- Exact ordered cards and RNG across public declaration/redraw timing. -/
def DeclarationRandomExact (g : Game) (m : Bool) (g' : Game) : Prop :=
  match pending (declared g m) with
  | some _ => g'.seats = g.seats ∧ g'.rng = g.rng
  | none => RoundExact (declared g m).declarations g.seats g.rng g'.seats g'.rng

theorem declaration_exact (g : Game) (m : Bool)
    (hp : g.phase = .Mulligan) (ho : g.outcome = none) (hw : g.priority_point = none)
    (hlegal : m = true → (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7)
    (hs : ∀ p, (get g.seats p).hand.length + (get g.seats p).library.length = 40)
    (hm : ∀ p, get (declared g m).declarations p = some .Mulligan → (get g.mulligans p).val < 7)
    (ht : g.triggers.pending.val = []) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ DeclarationRandomExact g m r.2 ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with mulligan_menu_spec g hp ho hw ht
  rw [contains_refines]
  simp only [alloc.vec.Vec.deref]
  have hmem : (if m then Action.Mulligan else Action.Keep) ∈ v.val := by
    rw [v_post]
    cases hmval : m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp
    · have h := hlegal hmval
      simp [h]
  simp only [bind_ok, Slice.from_val, hmem, decide_true, ↓reduceIte]
  cases hmval : m <;> simp [action_eq, player_index_exact, round1_same]
  all_goals
    have hb := actor_index_bound g.actor
    step
    rw [next_declaration_refines]
    simp only [bind_ok]
    generalize hx : first (!g.kept.val[0] && a.val[0].isNone)
      (!g.kept.val[1] && a.val[1].isNone) = o
    cases o with
    | none =>
      have hma : ∀ p, get a p = some .Mulligan → (get g.mulligans p).val < 7 := by
        simpa only [hmval, declared, Bool.false_eq_true, ↓reduceIte, ← a_post] using hm
      step with round_exact a g.seats g.rng g.kept g.mulligans g.bottom hs hma
        as ⟨ss, rr, kk, mm, bb, hresolve⟩
      rw [advance_exact]
      simp only [bind_ok, advance_triggers, advance_outcome, ho,
        TriggerPlacement.empty_actor_eq _ ht, core.option.Option.is_none,
        Option.isNone_none, ↓reduceIte, WP.spec_ok]
      constructor
      · trivial
      · simp only [DeclarationRandomExact, declared, pending, Bool.false_eq_true, ↓reduceIte, ← a_post, hx]
        unfold advanceGame
        split_ifs <;> exact hresolve
    | some j =>
      dsimp only
      split_ifs <;> simp_all [DeclarationRandomExact, declared, pending]

theorem initial_complete (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Inv (OpeningRound.get decks) g ∧ InitialExact seed decks g ⦄ := by
  exact WP.spec_and (initialized seed decks) (initial_exact seed decks)

theorem declaration_complete {decks g} (h : Inv decks g) (hp : g.phase = .Mulligan) (m : Bool)
    (hl : m = true → (get g.mulligans (actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ Inv decks r.2 ∧
      TwoDeck.Valid (fun p => deckWhite (decks (finPlayer p))) (TwoDeck.abstract r.2) ∧
      DeclarationEffect g m r.2 ∧ DeclarationRandomExact g m r.2 ⦄ := by
  have hb := declared_base h hp m hl
  apply WP.spec_mono (WP.spec_and (OpeningAPI.declaration_valid h hp m hl)
    (declaration_exact g m hp h.outcome (by simpa [hp] using h.point) (by simpa using hl)
      (fun p => (h.seats p).total) hb.declarations h.triggers_empty))
  rintro ⟨result, g'⟩ ⟨⟨hr, hi, hv, he⟩, ⟨_, hx⟩⟩
  exact ⟨hr, hi, hv, he, hx⟩

end OpeningExact
