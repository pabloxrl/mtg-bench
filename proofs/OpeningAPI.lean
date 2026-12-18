import OpeningInvariant

open Aeneas Aeneas.Std mtg_engine

namespace OpeningAPI
open Opening OpeningActions OpeningRound OpeningTransition OpeningInvariant

deriving instance DecidableEq for Player
deriving instance DecidableEq for Phase

@[simp] theorem player_ne (p q : Player) :
    core.cmp.PartialEq.ne.trait_default Player.Insts.CoreCmpPartialEqPlayer p q = .ok (decide (p ≠ q)) := by
  cases p <;> cases q <;> simp [core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]

def menu (g : Game) : List Action :=
  if g.phase = .Mulligan then
    if (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7 then [.Keep, .Mulligan, .Concede]
    else [.Keep, .Concede]
  else bottoms (OpeningRound.get g.seats (actorFin g.actor)).hand.length ++ [.Concede]

theorem menu_spec {decks g} (h : Inv decks g) (hp : g.phase = .Mulligan ∨ g.phase = .Bottom) :
    Game.legal_actions g ⦃ v => v.val = menu g ⦄ := by
  rcases hp with hp | hp
  · apply WP.spec_mono (mulligan_menu_spec g hp h.outcome (by simpa [hp] using h.point))
    intro v hv
    simpa [menu, hp] using hv
  · apply WP.spec_mono (bottom_menu_spec g hp h.outcome (by simpa [hp] using h.point) (by simpa using (h.seats (actorFin g.actor)).hand_bound))
    intro v hv
    simpa [menu, hp] using hv

theorem wrong_player (g : Game) (p : Player) (a : Action) (ho : g.outcome = none) (hp : p ≠ g.actor) :
    Game.apply g p a = .ok (.Err (.WrongPlayer g.actor p), g) := by
  simp [Game.apply, ho, core.option.Option.is_some, player_ne, hp]

theorem game_over (g : Game) (p : Player) (a : Action) (ho : g.outcome.isSome = true) :
    Game.apply g p a = .ok (.Err .GameOver, g) := by
  simp [Game.apply, core.option.Option.is_some, ho]

theorem illegal_unchanged {decks g} (h : Inv decks g)
    (hp : g.phase = .Mulligan ∨ g.phase = .Bottom) (a : Action) (ha : a ∉ menu g) :
    Game.apply g g.actor a ⦃ r => r.1 = .Err (.IllegalAction a g.phase) ∧ r.2 = g ⦄ := by
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome, Bool.false_eq_true,
    ↓reduceIte, player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with menu_spec h hp
  rw [contains_refines]
  simp [alloc.vec.Vec.deref, v_post, ha]

theorem concede_spec {decks g} (h : Inv decks g)
    (hp : g.phase = .Mulligan ∨ g.phase = .Bottom) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧
      r.2 = { g with outcome := some { winner := Foundation.other g.actor, reason := .Concession } } ⦄ := by
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome, Bool.false_eq_true,
    ↓reduceIte, player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with menu_spec h hp
  rw [contains_refines]
  have hmem : Action.Concede ∈ v.val := by
    rw [v_post]
    unfold menu
    split_ifs <;> simp
  simp [alloc.vec.Vec.deref, hmem, player_index_exact, Foundation.player_other_refines]

theorem concession_valid {decks g} (h : Inv decks g) :
    TwoDeck.Valid (fun p => deckWhite (decks (finPlayer p)))
      (TwoDeck.abstract { g with outcome := some { winner := Foundation.other g.actor, reason := .Concession } }) := by
  have hv := OpeningInvariant.valid h
  unfold TwoDeck.Valid at hv ⊢
  rcases hv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, ?_⟩
  simp only [TwoDeck.abstract, h.outcome, Option.map_none] at h24
  cases hact : g.actor <;>
    simpa [TwoDeck.abstract, TwoDeck.loss, hact, Foundation.other, TwoDeck.player, TwoDeck.other] using h24

theorem concede_preserves {decks g} (h : Inv decks g)
    (hp : g.phase = .Mulligan ∨ g.phase = .Bottom) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧
      TwoDeck.Valid (fun p => deckWhite (decks (finPlayer p))) (TwoDeck.abstract r.2) ⦄ := by
  apply WP.spec_mono (concede_spec h hp)
  rintro ⟨result, g'⟩ ⟨hr, rfl⟩
  exact ⟨hr, concession_valid h⟩

theorem declaration_valid {decks g} (h : Inv decks g) (hp : g.phase = .Mulligan) (m : Bool)
    (hl : m = true → (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ Inv decks r.2 ∧
      TwoDeck.Valid (fun p => deckWhite (decks (finPlayer p))) (TwoDeck.abstract r.2) ∧
      DeclarationEffect g m r.2 ⦄ := by
  apply WP.spec_mono (declaration_preserves h hp m hl)
  rintro ⟨result, g'⟩ ⟨hr, hi, he⟩
  exact ⟨hr, hi, OpeningInvariant.valid hi, he⟩

theorem bottom_valid {decks g} (h : Inv decks g) (hp : g.phase = .Bottom) (index : Usize)
    (hi : index.val < (OpeningRound.get g.seats (actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r =>
      r.1 = .Ok () ∧ Inv decks r.2 ∧
      TwoDeck.Valid (fun p => deckWhite (decks (finPlayer p))) (TwoDeck.abstract r.2) ∧
      BottomEffect g index r.2 ⦄ := by
  apply WP.spec_mono (bottom_preserves h hp index hi)
  rintro ⟨result, g'⟩ ⟨hr, hv, he⟩
  exact ⟨hr, hv, OpeningInvariant.valid hv, he⟩

end OpeningAPI
