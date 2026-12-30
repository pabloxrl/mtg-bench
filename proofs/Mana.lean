import Foundation

open Aeneas Aeneas.Std mtg_engine

namespace Mana

noncomputable section

-- Source-selection refinement for the actual legacy replay adapter.
-- Runtime casts instead use explicit ManaPool.pay (InteractionMana).
-- These theorems do not establish the new Game casting transition.

deriving instance DecidableEq, Inhabited for cards.Color
def catalog : Array cards.Facts 60#usize := cards.CATALOG

theorem catalog_ok : cards.CATALOG = catalog := rfl

noncomputable instance : Inhabited cards.Facts := ⟨catalog.val[0]⟩

@[simp] theorem clone_permanent (p : Permanent) :
    Permanent.Insts.CoreCloneClone.clone p = .ok p := by
  cases ht : p.token <;> simp [Permanent.Insts.CoreCloneClone.clone, ht,
    core.option.Option.Insts.CoreCloneClone.clone, tokens.Definition.Insts.CoreCloneClone, tokens.Definition.Insts.CoreCloneClone.clone, cards.Card.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU8.clone, core.clone.impls.CloneBool.clone,
    core.clone.impls.CloneU16.clone, spells.Temporary.Insts.CoreCloneClone.clone, lift]
  all_goals rw [←ht]

@[simp] theorem color_eq (a b : cards.Color) :
    cards.Color.Insts.CoreCmpPartialEqColor.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [cards.Color.Insts.CoreCmpPartialEqColor.eq, cards.Color.read_discriminant]

/-- Read-only card facts, for precisely the closed catalog. -/
noncomputable def facts (c : cards.Card) : cards.Facts := catalog.val[c.val]!

theorem expanded_facts_refines (c : cards.Card) (hc : c.val < 60) :
    cards.Card.facts c = .ok (facts c) := by
  have hidx : c.val < catalog.val.length := by
    rw [Array.property]
    scalar_tac
  simp [cards.Card.facts, catalog_ok, Array.index_usize, facts, List.getElem?_eq_getElem hidx]

theorem catalog_facts_refines (c : cards.Card) (hc : c.val < 52) :
    cards.Card.facts c = .ok (facts c) := by
  have hidx : c.val < catalog.val.length := by
    rw [Array.property]
    scalar_tac
  simp [cards.Card.facts, catalog_ok, Array.index_usize, facts, List.getElem?_eq_getElem hidx]

theorem facts_all_refines (c : cards.Card) (hc : c.val < 34) :
    cards.Card.facts c = .ok (facts c) := catalog_facts_refines c (by omega)

theorem facts_refines (c : cards.Card) (hc : c.val < 34) :
    cards.Card.facts c = .ok (facts c) := facts_all_refines c (by omega)

/-- Exact land classification for the complete selected registry, including Island. -/
theorem expanded_land_refines (c : cards.Card) (hc : c.val < 60) :
    cards.Card.is_land c = .ok (decide (c.val = 0 ∨ c.val = 7 ∨ c.val = 19 ∨ c.val = 37)) := by
  have all : ∀ i : Fin 60,
      cards.Card.is_land (Usize.ofNat i.val (by scalar_tac)) =
        .ok (decide (i.val = 0 ∨ i.val = 7 ∨ i.val = 19 ∨ i.val = 37)) := by
    intro i
    fin_cases i <;> simp [cards.Card.is_land,cards.Card.facts,cards.CATALOG,Array.index_usize,
      registry.CardType.Insts.CoreCmpPartialEqCardType.eq,registry.CardType.read_discriminant]
  exact all ⟨c.val,hc⟩

theorem catalog_land_refines (c : cards.Card) (hc : c.val < 52) :
    cards.Card.is_land c = .ok (decide (c.val = 0 ∨ c.val = 7 ∨ c.val = 19 ∨ c.val = 37)) := by
  have all : ∀ i : Fin 52,
      cards.Card.is_land (Usize.ofNat i.val (by scalar_tac)) =
        .ok (decide (i.val = 0 ∨ i.val = 7 ∨ i.val = 19 ∨ i.val = 37)) := by
    intro i
    fin_cases i <;> simp [cards.Card.is_land,cards.Card.facts,cards.CATALOG,Array.index_usize,
      registry.CardType.Insts.CoreCmpPartialEqCardType.eq,registry.CardType.read_discriminant]
  exact all ⟨c.val,hc⟩

@[simp] theorem land_all_refines (c : cards.Card) (hc : c.val < 34) :
    cards.Card.is_land c = .ok (decide (c.val = 0 ∨ c.val = 7 ∨ c.val = 19)) := by
  have h := Foundation.land_all_refines ⟨c.val, by omega⟩
  simpa [Bool.or_assoc] using h

@[simp] theorem land_refines (c : cards.Card) (hc : c.val < 34) :
    cards.Card.is_land c = .ok (decide (c.val = 0 ∨ c.val = 7 ∨ c.val = 19)) := by
  have h := Foundation.land_refines ⟨c.val, hc⟩
  simpa [Bool.or_assoc] using h

theorem expanded_permanent_land_refines (p : Permanent) (hc : p.card.val < 60) :
    Permanent.is_land p = .ok (p.token.isNone &&
      decide (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) := by
  cases ht : p.token <;> simp [Permanent.is_land, ht, core.option.Option.is_none,
    expanded_land_refines p.card hc]

theorem permanent_land_refines (p : Permanent) (hc : p.card.val < 52) :
    Permanent.is_land p = .ok (p.token.isNone &&
      decide (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) := by
  cases ht : p.token <;> simp [Permanent.is_land, ht, core.option.Option.is_none,
    catalog_land_refines p.card hc]

/-- Availability is about the original board, not the changing accumulator. -/
def available (p : Permanent) : Bool :=
  (p.token.isNone && (p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37)) && !p.tapped

def matching (color : cards.Color) (p : Permanent) : Bool :=
  available p && decide ((facts p.card).color = color)

/-- Eligible positions in increasing board order. -/
def scanned (accept : Nat → Bool) (n : Nat) : List Nat :=
  (List.range n).filter accept

def matchingAt (board : List Permanent) (color : cards.Color) (i : Nat) : Bool :=
  (board[i]?).any (matching color)

def availableAt (board : List Permanent) (i : Nat) : Bool :=
  (board[i]?).any available

theorem scanned_succ (accept : Nat → Bool) (n : Nat) :
    scanned accept (n + 1) = scanned accept n ++ (if accept n then [n] else []) := by
  simp [scanned, List.range_succ, List.filter_append, List.filter_cons]

theorem scanned_mem {accept : Nat → Bool} {n i : Nat} :
    i ∈ scanned accept n ↔ i < n ∧ accept i = true := by simp [scanned]

theorem scanned_prefix (accept : Nat → Bool) {n m : Nat} (h : n ≤ m) :
    scanned accept n <+: scanned accept m := by
  apply List.IsPrefix.filter
  refine ⟨(List.range (m - n)).map (fun x => n + x), ?_⟩
  rw [← List.range_add, Nat.add_sub_of_le h]

theorem scan_complete {accept : Nat → Bool} {n m cost : Nat}
    (hn : n ≤ m) (hc : (scanned accept n).length ≤ cost)
    (hend : n = m ∨ (scanned accept n).length = cost) :
    scanned accept n = (scanned accept m).take cost := by
  rcases hend with rfl | he
  · exact (List.take_of_length_le hc).symm
  · simpa [he] using (List.prefix_iff_eq_take.mp (scanned_prefix accept hn))

@[step] theorem colored_scan (board : alloc.vec.Vec Permanent) (colored : U16)
    (color : cards.Color) (hb : board.length ≤ 40)
    (hc : ∀ p ∈ board.val, p.card.val < 52) :
    Game.legacy_payment_loop0 colored color board (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      ∃ n, n ≤ board.length ∧ r.val.map UScalar.val = scanned (matchingAt board.val color) n ∧
        r.length ≤ colored.val ∧ (n = board.length ∨ r.length = colored.val) ⦄ := by
  unfold Game.legacy_payment_loop0
  apply loop.spec_decr_nat
    (fun x => board.length - x.2.val)
    (fun x => x.2.val ≤ board.length ∧
      x.1.val.map UScalar.val = scanned (matchingAt board.val color) x.2.val ∧
      x.1.length ≤ colored.val)
  · rintro ⟨r, i⟩ ⟨hi, hr, hlen⟩
    dsimp only at hi hr hlen
    unfold Game.legacy_payment_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len board
    · have hidx : i.val < board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step with UScalar.cast_inBounds_spec as ⟨cost, cost_eq⟩
      by_cases hcost : alloc.vec.Vec.len r < cost
      · simp only [hcost, ↓reduceIte]
        step
        have hp : p.card.val < 52 := hc p (by rw [p_post]; exact List.getElem_mem _)
        simp only [clone_permanent, bind_ok, permanent_land_refines p hp]
        split_ifs with hland htapped
        all_goals try (rw [catalog_facts_refines p.card hp]; simp only [bind_ok, color_eq]; split_ifs)
        all_goals step
        all_goals try step
        all_goals
          simp_all [scanned_succ, matchingAt, matching, available, List.getElem?_eq_getElem, List.map_append]
        all_goals scalar_tac
      · simp only [hcost, ↓reduceIte, WP.spec_ok]
        exact ⟨i.val, hi, hr, hlen, Or.inr (by scalar_tac)⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨i.val, hi, hr, hlen, Or.inl (by scalar_tac)⟩
  · simp [scanned, alloc.vec.Vec.new]

@[step] theorem colored_selection (board : alloc.vec.Vec Permanent) (colored : U16)
    (color : cards.Color) (hb : board.length ≤ 40)
    (hc : ∀ p ∈ board.val, p.card.val < 52) :
    Game.legacy_payment_loop0 colored color board (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      r.val.map UScalar.val = (scanned (matchingAt board.val color) board.length).take colored.val ⦄ := by
  apply WP.spec_mono (colored_scan board colored color hb hc)
  rintro r ⟨n, hn, hr, hlen, hend⟩
  have he : (scanned (matchingAt board.val color) n).length = r.length := by
    rw [← hr, List.length_map]
  rw [hr]
  exact scan_complete hn (by omega) (by rcases hend with h | h; exact Or.inl h; exact Or.inr (by omega))

theorem contains_indices (xs : Slice Usize) (a : Usize) :
    core.slice.Slice.contains core.cmp.PartialEqUsize xs a =
      .ok (decide (a ∈ xs.val)) := by
  unfold core.slice.Slice.contains
  change List.anyM (core.cmp.PartialEqUsize.eq a) xs.val = _
  generalize xs.val = l
  induction l with
  | nil => simp [List.anyM, pure_tc_eq]
  | cons x l ih =>
    by_cases h : a = x <;> simp [List.anyM, core.cmp.PartialEqUsize, ih, h, pure_tc_eq, lift]

def remainingAt (board : List Permanent) (prior : List Nat) (i : Nat) : Bool :=
  availableAt board i && !decide (i ∈ prior)

theorem mem_values (xs : List Usize) (i : Usize) :
    i ∈ xs ↔ i.val ∈ xs.map UScalar.val := by
  constructor
  · intro h; exact List.mem_map.mpr ⟨i, h, rfl⟩
  · intro h
    obtain ⟨j, hj, he⟩ := List.mem_map.mp h
    have : j = i := by scalar_tac
    simpa [this] using hj

@[step] theorem generic_scan (board : alloc.vec.Vec Permanent) (colored generic : U16)
    (prior : alloc.vec.Vec Usize) (hb : board.length ≤ 40)
    (hc : ∀ p ∈ board.val, p.card.val < 52)
    (ht : colored.val + generic.val ≤ 6)
    (hlen : prior.length ≤ colored.val + generic.val) :
    Game.legacy_payment_loop1 colored generic board prior 0#usize ⦃ r =>
      ∃ n, n ≤ board.length ∧
        r.val.map UScalar.val = prior.val.map UScalar.val ++
          scanned (remainingAt board.val (prior.val.map UScalar.val)) n ∧
        r.length ≤ colored.val + generic.val ∧
        (n = board.length ∨ r.length = colored.val + generic.val) ⦄ := by
  unfold Game.legacy_payment_loop1
  apply loop.spec_decr_nat
    (fun x => board.length - x.2.val)
    (fun x => x.2.val ≤ board.length ∧
      x.1.val.map UScalar.val = prior.val.map UScalar.val ++
        scanned (remainingAt board.val (prior.val.map UScalar.val)) x.2.val ∧
      x.1.length ≤ colored.val + generic.val)
  · rintro ⟨r, i⟩ ⟨hi, hr, hlen⟩
    dsimp only at hi hr hlen
    have hmem : i ∈ r.val ↔ i.val ∈ prior.val.map UScalar.val := by
      rw [mem_values, hr]
      simp [scanned_mem]
    unfold Game.legacy_payment_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len board
    · have hidx : i.val < board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨total, total_eq⟩
      step with UScalar.cast_inBounds_spec as ⟨cost, cost_eq⟩
      by_cases hcost : alloc.vec.Vec.len r < cost
      · simp only [hcost, ↓reduceIte]
        step
        have hp : p.card.val < 52 := hc p (by rw [p_post]; exact List.getElem_mem _)
        simp only [clone_permanent, bind_ok, permanent_land_refines p hp]
        split_ifs with hland htapped
        all_goals try (rw [contains_indices]; simp only [bind_ok, alloc.vec.Vec.deref]; split_ifs)
        all_goals step
        all_goals try step
        all_goals
          simp_all [scanned_succ, remainingAt, availableAt, available, List.map_append, List.append_assoc]
        all_goals scalar_tac
      · simp only [hcost, ↓reduceIte, WP.spec_ok]
        exact ⟨i.val, hi, hr, hlen, Or.inr (by scalar_tac)⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨i.val, hi, hr, hlen, Or.inl (by scalar_tac)⟩
  · simp [scanned, hlen]

@[step] theorem generic_selection (board : alloc.vec.Vec Permanent) (colored generic : U16)
    (prior : alloc.vec.Vec Usize) (hb : board.length ≤ 40)
    (hc : ∀ p ∈ board.val, p.card.val < 52)
    (ht : colored.val + generic.val ≤ 6)
    (hlen : prior.length ≤ colored.val + generic.val) :
    Game.legacy_payment_loop1 colored generic board prior 0#usize ⦃ r =>
      r.val.map UScalar.val = prior.val.map UScalar.val ++
        (scanned (remainingAt board.val (prior.val.map UScalar.val)) board.length).take
          (colored.val + generic.val - prior.length) ⦄ := by
  apply WP.spec_mono (generic_scan board colored generic prior hb hc ht hlen)
  rintro r ⟨n, hn, hr, hlen, hend⟩
  have he : r.length = prior.length +
      (scanned (remainingAt board.val (prior.val.map UScalar.val)) n).length := by
    simpa using congrArg List.length hr
  rw [hr]
  congr 1
  apply scan_complete hn (by omega)
  rcases hend with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

noncomputable def paymentSpec (board : List Permanent) (c : cards.Card) : Option (List Nat) :=
  let f := facts c
  let first := (scanned (matchingAt board f.color) board.length).take f.colored.val
  if first.length ≠ f.colored.val then none
  else
    let all := first ++ (scanned (remainingAt board first) board.length).take f.generic.val
    if all.length = f.colored.val + f.generic.val then some all else none

theorem cost_bound (c : cards.Card) (hc : c.val < 52) :
    (facts c).colored.val + (facts c).generic.val ≤ 6 := by
  have all : ∀ i : Fin 52, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
        f.colored.val + f.generic.val ≤ 6 := by
    intro i f hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst f <;> decide +kernel
  exact all ⟨c.val,hc⟩ (facts c) (catalog_facts_refines c hc)

@[step] theorem payment_refines (g : Game) (c : cards.Card) (hc : c.val < 52)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40)
    (hcards : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val,
      p.card.val < 52) :
    Game.legacy_payment g c ⦃ r => r.map (fun v => v.val.map UScalar.val) =
      paymentSpec (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val c ⦄ := by
  have hcost := cost_bound c hc
  unfold Game.legacy_payment
  rw [catalog_facts_refines c (by omega), Foundation.player_index_refines]
  cases ha : g.active <;> simp only [bind_ok]
  all_goals
    simp only [ha, TwoDeck.player, TwoDeck.atPlayer] at hb hcards ⊢
    step
    step with colored_selection
    step with UScalar.cast_inBounds_spec
    have hl : result.length =
        ((scanned (matchingAt s.board.val (facts c).color) s.board.length).take (facts c).colored.val).length := by
      simpa using congrArg List.length result_post
    split_ifs with hfirst
    · simp_all [paymentSpec]
    · step with generic_selection
      step
      step with UScalar.cast_inBounds_spec
      have hl1 : result1.length = (result1.val.map UScalar.val).length := by simp
      split <;> simp_all [paymentSpec]
      all_goals scalar_tac

theorem scanned_nodup (accept : Nat → Bool) (n : Nat) :
    (scanned accept n).Nodup := (List.nodup_range).filter accept

theorem matching_available {board : List Permanent} {color : cards.Color} {i : Nat}
    (h : matchingAt board color i = true) : availableAt board i = true := by
  unfold matchingAt availableAt at *
  cases hp : board[i]? <;> simp_all [matching]

/-- Removing any distinct available choices leaves exactly the unused capacity. -/
theorem remaining_count (board : List Permanent) (prior : List Nat)
    (hn : prior.Nodup)
    (hs : ∀ i ∈ prior, i < board.length ∧ availableAt board i = true) :
    (scanned (remainingAt board prior) board.length).length =
      (scanned (availableAt board) board.length).length - prior.length := by
  have hsub : prior.toFinset ⊆ (scanned (availableAt board) board.length).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (scanned_mem.mpr (hs i (List.mem_toFinset.mp hi)))
  have he : (scanned (remainingAt board prior) board.length).toFinset =
      (scanned (availableAt board) board.length).toFinset \ prior.toFinset := by
    ext i
    simp [scanned_mem, remainingAt, and_assoc]
  have hh := Finset.card_sdiff_of_subset hsub
  rw [← he, List.toFinset_card_of_nodup (scanned_nodup _ _),
    List.toFinset_card_of_nodup (scanned_nodup _ _), List.toFinset_card_of_nodup hn] at hh
  exact hh

def Payable (board : List Permanent) (c : cards.Card) : Prop :=
  (facts c).colored.val ≤ (scanned (matchingAt board (facts c).color) board.length).length ∧
  (facts c).colored.val + (facts c).generic.val ≤ (scanned (availableAt board) board.length).length

theorem payment_iff (board : List Permanent) (c : cards.Card) :
    (paymentSpec board c).isSome = true ↔ Payable board c := by
  let first := (scanned (matchingAt board (facts c).color) board.length).take (facts c).colored.val
  have hn : first.Nodup := (List.take_sublist _ _).nodup (scanned_nodup _ _)
  have hs : ∀ i ∈ first, i < board.length ∧ availableAt board i = true := by
    intro i hi
    have hh := scanned_mem.mp (List.mem_of_mem_take hi)
    exact ⟨hh.1, matching_available hh.2⟩
  have hcount := remaining_count board first hn hs
  have hf : first.length = min (facts c).colored.val
      (scanned (matchingAt board (facts c).color) board.length).length := by simp [first]
  have hsub : first.toFinset ⊆ (scanned (availableAt board) board.length).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (scanned_mem.mpr (hs i (List.mem_toFinset.mp hi)))
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn, List.toFinset_card_of_nodup (scanned_nodup _ _)] at hle
  by_cases hcol : (facts c).colored.val ≤
      (scanned (matchingAt board (facts c).color) board.length).length
  · have hfe : first.length = (facts c).colored.val := by simp [first, hcol]
    rw [hfe] at hcount hle
    simp only [paymentSpec]
    change (if first.length ≠ _ then none else
      if (first ++ _).length = _ then some _ else none).isSome = true ↔ _
    rw [hfe]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.length_append, List.length_take, hfe,
      Nat.add_left_cancel_iff, Option.isSome_ite, Option.isSome_some, Option.isSome_none,
      Bool.ite_eq_true_distrib, and_true, and_false, or_false]
    simp only [Payable, hcol, true_and]
    rw [hcount]
    omega
  · have hfe : first.length ≠ (facts c).colored.val := by simp [first]; omega
    simp only [paymentSpec]
    change (if first.length ≠ _ then none else
      if (first ++ _).length = _ then some _ else none).isSome = true ↔ _
    simp [hfe, Payable, hcol]

theorem payment_sound (board : List Permanent) (c : cards.Card) (ids : List Nat)
    (h : paymentSpec board c = some ids) :
    ids.Nodup ∧ ids.length = (facts c).colored.val + (facts c).generic.val ∧
    (∀ i ∈ ids, i < board.length ∧ availableAt board i = true) ∧
    (facts c).colored.val ≤ (ids.filter (matchingAt board (facts c).color)).length := by
  simp only [paymentSpec] at h
  split_ifs at h with hc ht <;> try contradiction
  simp only [Option.some.injEq] at h
  subst ids
  let first := (scanned (matchingAt board (facts c).color) board.length).take (facts c).colored.val
  let rest := (scanned (remainingAt board first) board.length).take (facts c).generic.val
  have hf : ∀ i ∈ first, i < board.length ∧ matchingAt board (facts c).color i = true := by
    intro i hi; exact scanned_mem.mp (List.mem_of_mem_take hi)
  have hr : ∀ i ∈ rest, i < board.length ∧ availableAt board i = true ∧ i ∉ first := by
    intro i hi
    simpa [remainingAt, and_assoc] using (scanned_mem.mp (List.mem_of_mem_take hi))
  refine ⟨?_, ht, ?_, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨(List.take_sublist _ _).nodup (scanned_nodup _ _),
      (List.take_sublist _ _).nodup (scanned_nodup _ _), ?_⟩
    intro i hi j hj he
    subst j
    exact (hr i hj).2.2 hi
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact ⟨(hf i hi).1, matching_available (hf i hi).2⟩
    · exact ⟨(hr i hi).1, (hr i hi).2.1⟩
  · have he : first.filter (matchingAt board (facts c).color) = first :=
      List.filter_eq_self.mpr (fun i hi => (hf i hi).2)
    change (facts c).colored.val ≤ ((first ++ rest).filter _).length
    rw [List.filter_append, he, List.length_append]
    have hh : first.length = (facts c).colored.val := by simpa [first] using hc
    omega

/-- Total correctness, including insufficient colored or total mana. -/
@[step] theorem payment_checked (g : Game) (c : cards.Card) (hc : c.val < 52)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40)
    (hcards : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val,
      p.card.val < 52) :
    Game.legacy_payment g c ⦃ r =>
      (r.isSome = true ↔ Payable (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val c) ∧
      (r.map (fun v => v.val.map UScalar.val) = paymentSpec
        (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val c) ∧
      ∀ v, r = some v →
        (v.val.map UScalar.val).Nodup ∧
        v.length = (facts c).colored.val + (facts c).generic.val ∧
        (∀ i ∈ v.val, i.val < (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ∧
          availableAt (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val i.val = true) ∧
        (facts c).colored.val ≤ ((v.val.map UScalar.val).filter
          (matchingAt (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val (facts c).color)).length ⦄ := by
  apply WP.spec_mono (payment_refines g c hc hb hcards)
  intro r hr
  have hs := congrArg Option.isSome hr
  simp only [Option.isSome_map] at hs
  refine ⟨by rw [hs]; exact payment_iff _ _, hr, ?_⟩
  intro v hv
  rw [hv] at hr
  have hsound := payment_sound _ c (v.val.map UScalar.val) hr.symm
  refine ⟨hsound.1, by simpa using hsound.2.1, ?_, hsound.2.2.2⟩
  intro i hi
  exact hsound.2.2.1 i.val (List.mem_map.mpr ⟨i, hi, rfl⟩)

end

end Mana
