import InteractionCreatureTargets
import InteractionDamageResolution

open Aeneas Aeneas.Std mtg_engine

namespace InteractionEffects
open InteractionCreatureTargets InteractionCreatureDamage

structure BoardReady (board : alloc.vec.Vec Permanent) (budget : Nat) : Prop where
  bound : board.length ≤ 40
  cards : ∀ p ∈ board.val, p.card.val < 52
  ids : ∀ p ∈ board.val, p.id.val < 80
  unique : ∀ p ∈ board.val, ∀ q ∈ board.val, p.id = q.id → p = q
  toughness : ∀ p ∈ board.val,
    (Mana.facts p.card).toughness.val ≤ 32767 ∧
    -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
    ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767
  damage : ∀ p ∈ board.val, p.damage.val + budget ≤ 65535

def Ready (g : Game) (budget : Nat) : Prop :=
  ∀ i : Fin 2, BoardReady g.seats[i.val].board budget

theorem weaken (g : Game) (a b : Nat) (h : Ready g a) (hle : b ≤ a) : Ready g b := by
  intro i
  have d := h i
  exact ⟨d.bound, d.cards, d.ids, d.unique, d.toughness, fun p hp => by have := d.damage p hp; omega⟩

/-- The budget reserves damage for both instructions, including repeated IDs. -/
theorem seat_budget (before after : Seat) (id : U8) (amount : U16) (remaining : Nat)
    (he : SeatEffect before after id amount)
    (hd : BoardReady before.board (amount.val + remaining)) :
    BoardReady after.board remaining := by
  obtain ⟨length, cards, ids, unique⟩ := seat_preserves before after id amount he hd.cards hd.ids hd.unique
  have toughness : ∀ p ∈ after.board.val,
      (Mana.facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767 := by
    intro p hp
    obtain ⟨old, hold, heq⟩ := seat_origin before after id amount he p hp
    have hc := congrArg TwoDeck.Permanent.card heq
    have ht := congrArg TwoDeck.Permanent.temporaryToughness heq
    simp only [marked, TwoDeck.permanent] at hc ht
    have hcard : old.card = p.card := UScalar.eq_of_val_eq hc
    simpa [hcard, ht] using hd.toughness old hold
  refine ⟨by rw [length]; exact hd.bound, cards, ids, unique, toughness, ?_⟩
  intro p hp
  obtain ⟨old, hold, heq⟩ := seat_origin before after id amount he p hp
  have damage := congrArg TwoDeck.Permanent.damage heq
  simp only [marked, TwoDeck.permanent] at damage
  have bound := hd.damage old hold
  split at damage <;> omega

/-- Target damage preserves the conditions needed for the next instruction. -/
theorem effect_ready (g r : Game) (target : Target) (amount : U16) (remaining : Nat)
    (hd : Ready g (amount.val + remaining)) (he : Effect g target amount r) :
    Ready r remaining := by
  cases target with
  | Player player =>
    obtain ⟨life, hl, hr⟩ := he
    subst r
    intro i
    have d := weaken g (amount.val + remaining) remaining hd (by omega) i
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    cases player <;> rcases hi with hi | hi <;>
      simpa [TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, hi] using d
  | Creature id =>
    simp only [Effect] at he
    split at he
    · obtain ⟨s0, s1, hr, h0, h1⟩ := he
      subst r
      intro i
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi with hi | hi
      · simpa [Array.set_val_eq, hi] using seat_budget g.seats[0] s0 id amount remaining h0 (hd 0)
      · simpa [Array.set_val_eq, hi] using seat_budget g.seats[1] s1 id amount remaining h1 (hd 1)
    · subst r
      exact weaken g (amount.val + remaining) remaining hd (by omega)

/-- Both correspondence and the remaining arithmetic budget are obtained from
    the actual operation, not assumed for its output. -/
@[step] theorem damage_ready (g : Game) (target : Target) (amount : U16) (remaining : Nat)
    (hd : Ready g (amount.val + remaining)) :
    Game.damage_target g target amount ⦃ r => Effect g target amount r ∧ Ready r remaining ⦄ := by
  step with damage g target amount (fun i => (hd i).bound) (fun i => (hd i).cards)
    (fun i => (hd i).unique) (fun i p hp => by have := (hd i).damage p hp; omega)
    as ⟨r, hr⟩
  exact ⟨hr, effect_ready g r target amount remaining hd hr⟩

/-- Damage changes only life and battlefield damage, never zones or priority. -/
def Frame (g r : Game) : Prop :=
  r = {g with seats := r.seats} ∧ ∀ i : Fin 2,
    r.seats[i.val].hand = g.seats[i.val].hand ∧
    r.seats[i.val].library = g.seats[i.val].library ∧
    r.seats[i.val].graveyard = g.seats[i.val].graveyard

theorem effect_frame (g r : Game) (target : Target) (amount : U16)
    (he : Effect g target amount r) : Frame g r := by
  cases target with
  | Player player =>
    obtain ⟨life, hl, hr⟩ := he
    subst r
    refine ⟨rfl, ?_⟩
    intro i
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    cases player <;> rcases hi with hi | hi <;>
      simp [TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, hi]
  | Creature id =>
    simp only [Effect] at he
    split at he
    · obtain ⟨s0, s1, hr, h0, h1⟩ := he
      subst r
      refine ⟨rfl, ?_⟩
      intro i
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi with hi | hi
      · simpa [Array.set_val_eq, hi] using And.intro h0.2.1 (And.intro h0.2.2.1 h0.2.2.2.1)
      · simpa [Array.set_val_eq, hi] using And.intro h1.2.1 (And.intro h1.2.2.1 h1.2.2.2.1)
    · subst r
      exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem frame_trans (g middle r : Game) (h1 : Frame g middle) (h2 : Frame middle r) : Frame g r := by
  constructor
  · calc
      r = {middle with seats := r.seats} := h2.1
      _ = {g with seats := r.seats} := by rw [h1.1]
  · intro i
    exact ⟨(h2.2 i).1.trans (h1.2 i).1,
      (h2.2 i).2.1.trans (h1.2 i).2.1, (h2.2 i).2.2.trans (h1.2 i).2.2⟩

def Effects (g : Game) (targets : Targets) (first second : U16) (r : Game) : Prop :=
  match targets with
  | .None => r = g
  | .One a => Effect g a first r
  | .Two a b => ∃ middle, Effect g a first middle ∧ Effect middle b second r

/-- Ordered multi-target execution preserves target-check domains between
    instructions, without any intervening state-based removal. -/
@[step] theorem effects (g : Game) (targets : Targets) (first second : U16)
    (hd : Ready g (first.val + second.val)) :
    InteractionDamageResolution.effects g targets first second ⦃ r =>
      Effects g targets first second r ∧ Ready r 0 ⦄ := by
  cases targets with
  | None =>
    simp only [InteractionDamageResolution.effects, WP.spec_ok, Effects]
    exact ⟨True.intro, weaken g _ 0 hd (by omega)⟩
  | One a =>
    unfold InteractionDamageResolution.effects
    step with damage_ready g a first second.val hd as ⟨r, hr, ready⟩
    exact ⟨hr, weaken r _ 0 ready (by omega)⟩
  | Two a b =>
    unfold InteractionDamageResolution.effects
    step with damage_ready g a first second.val hd as ⟨middle, hfirst, ready⟩
    step with damage_ready middle b second 0 (by simpa using ready) as ⟨r, hsecond, ready⟩
    exact ⟨⟨middle, hfirst, hsecond⟩, ready⟩

theorem effects_frame (g r : Game) (targets : Targets) (first second : U16)
    (he : Effects g targets first second r) : Frame g r := by
  cases targets with
  | None => subst r; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | One a => exact effect_frame g r a first he
  | Two a b =>
    obtain ⟨middle, h1, h2⟩ := he
    exact frame_trans g middle r (effect_frame g middle a first h1) (effect_frame middle r b second h2)

unseal Result

/-- A total specification in the fail-only Rust result model identifies an
    actual successful result; this does not add a game-rule assumption. -/
theorem exact_result {α : Type} (m : Result α) (P : α → Prop)
    (h : m ⦃ r => P r ⦄) : ∃ value, m = .ok value ∧ P value := by
  apply Aeneas.Data.Coinductive.DWP.induction (θ := WP.effectWP)
    (P := fun m _ => ∃ value, m = .ret value ∧ P value) ?_ ?_ h
  · intro value _ hp
    exact ⟨value, rfl, hp⟩
  · intro effect k s he
    exact False.elim he

end InteractionEffects
