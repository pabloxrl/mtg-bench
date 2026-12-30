import PermanentLookup
import InteractionPriority

open Aeneas Aeneas.Std mtg_engine

namespace InteractionTargets

def creature (p : Permanent) : Bool :=
  !(p.token.isNone && decide (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37))

def legal (g : Game) : Target → Bool
  | .Player _ => true
  | .Creature id =>
    match g.seats[0].board.val.find? (fun p => p.id == id) with
    | some p => creature p
    | none => match g.seats[1].board.val.find? (fun p => p.id == id) with
      | some p => creature p
      | none => false

/-- The selected scope has no player-target restrictions. -/
@[simp] theorem player_legal (g : Game) (p : Player) :
    Game.target_legal g (.Player p) = .ok true := rfl

/-- Missing, departed, or otherwise illegal targets have no effects. This is
    the actual Rust damage operation; no payment or zone is modified. -/
theorem illegal_target_unchanged (g : Game) (target : Target) (amount : U16)
    (h : Game.target_legal g target = .ok false) :
    Game.damage_target g target amount = .ok g := by
  simp [Game.damage_target, h]

@[step] theorem legal_refines (g : Game) (target : Target)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (hu : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q) :
    Game.target_legal g target ⦃ r => r = legal g target ⦄ := by
  cases target with
  | Player p => simp [legal]
  | Creature id =>
    unfold Game.target_legal
    step with CombatLookup.permanent_total g .One id (hb 0) (hu 0) as ⟨a, ha⟩
    simp only [TwoDeck.atPlayer, TwoDeck.player] at ha
    subst a
    cases h0 : g.seats[0].board.val.find? (fun p => p.id == id) with
    | some p =>
      simp only [h0]
      have hp := List.mem_of_find?_eq_some h0
      rw [Mana.permanent_land_refines p (hc 0 p hp)]
      have h0' : g.seats.val[0].board.val.find? (fun p => p.id == id) = some p := h0
      simp [legal, h0', creature]
    | none =>
      simp only [h0]
      step with CombatLookup.permanent_total g .Two id (hb 1) (hu 1) as ⟨b, hb'⟩
      simp only [TwoDeck.atPlayer, TwoDeck.player] at hb'
      subst b
      cases h1 : g.seats[1].board.val.find? (fun p => p.id == id) with
      | none =>
        have h0' : g.seats.val[0].board.val.find? (fun p => p.id == id) = none := h0
        have h1' : g.seats.val[1].board.val.find? (fun p => p.id == id) = none := h1
        simp [legal, h0', h1']
      | some p =>
        simp only [h1]
        have hp := List.mem_of_find?_eq_some h1
        rw [Mana.permanent_land_refines p (hc 1 p hp)]
        have h0' : g.seats.val[0].board.val.find? (fun p => p.id == id) = none := h0
        have h1' : g.seats.val[1].board.val.find? (fun p => p.id == id) = some p := h1
        simp [legal, h0', h1', creature]

/-- Player damage preserves every field except that player's life, and follows
    natural truncated subtraction, including lethal and overlethal damage. -/
@[step] theorem player_damage (g : Game) (p : Player) (amount : U16) :
    Game.damage_target g (.Player p) amount ⦃ r =>
      ∃ life, life.val = (TwoDeck.atPlayer g.seats (TwoDeck.player p)).life.val - amount.val ∧
        r = {g with seats := g.seats.set (match p with | .One => 0#usize | .Two => 1#usize) {(TwoDeck.atPlayer g.seats (TwoDeck.player p)) with life := life}} ⦄ := by
  unfold Game.damage_target
  simp only [player_legal, bind_ok, ↓reduceIte]
  rw [Foundation.player_index_refines]
  cases p <;> simp only [bind_ok]
  all_goals
    step as ⟨seat, hs⟩
    obtain ⟨life, hl, hv⟩ := Foundation.engine_life_refines seat.life amount
    rw [hl]
    simp only [bind_ok]
    step as ⟨old, back, hback⟩
    refine ⟨life, ?_, ?_⟩ <;> simp_all [TwoDeck.atPlayer, TwoDeck.player, MtgSpec.loseLife]

end InteractionTargets
