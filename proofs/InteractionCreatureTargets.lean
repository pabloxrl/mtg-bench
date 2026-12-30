import InteractionCreatureDamage

open Aeneas Aeneas.Std mtg_engine

namespace InteractionCreatureTargets
open InteractionCreatureDamage

def SeatEffect (before after : Seat) (id : U8) (amount : U16) : Prop :=
  after.life = before.life ∧ after.hand = before.hand ∧
  after.library = before.library ∧ after.graveyard = before.graveyard ∧
  after.board.val.map TwoDeck.permanent = before.board.val.map (marked id amount)

/-- The actual outer loop visits seat two and then stops. -/
@[step] theorem second_seat (g : Game) (amount : U16) (id : U8)
    (hb : g.seats[1].board.length ≤ 40)
    (catalog : ∀ p ∈ g.seats[1].board.val, p.card.val < 60)
    (hadd : ∀ p ∈ g.seats[1].board.val, p.id = id → p.damage.val + amount.val ≤ 65535) :
    Game.damage_target_loop0 g amount id 1#usize ⦃ r =>
      ∃ s, r = {g with seats := g.seats.set 1#usize s} ∧ SeatEffect g.seats[1] s id amount ⦄ := by
  unfold Game.damage_target_loop0
  unfold loop
  simp only [Game.damage_target_loop0.body, show 1#usize < 2#usize by decide, ↓reduceIte]
  step with scan g amount id 1#usize (by decide) g.seats[1] rfl hb catalog hadd
    as ⟨result, s, hr, hl, hh, hlib, hg, hboard⟩
  simp only [hr, fields]
  step as ⟨next, hnext⟩
  have hn : next = 2#usize := by scalar_tac
  subst next
  unfold loop
  simp only [Game.damage_target_loop0.body, show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, WP.spec_ok]
  exact ⟨s, rfl, hl, hh, hlib, hg, hboard⟩

/-- Actual creature damage scans both seats exactly once, including all
    duplicate matches if malformed identities were supplied. Uniqueness is
    a separate reachable-state condition, not silently assumed here. -/
@[step] theorem both_seats (g : Game) (amount : U16) (id : U8)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (catalog : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (hadd : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      p.id = id → p.damage.val + amount.val ≤ 65535) :
    Game.damage_target_loop0 g amount id 0#usize ⦃ r =>
      ∃ s0 s1, r = {g with seats := (g.seats.set 0#usize s0).set 1#usize s1} ∧
        SeatEffect g.seats[0] s0 id amount ∧ SeatEffect g.seats[1] s1 id amount ⦄ := by
  unfold Game.damage_target_loop0
  unfold loop
  simp only [Game.damage_target_loop0.body, show 0#usize < 2#usize by decide, ↓reduceIte]
  step with scan g amount id 0#usize (by decide) g.seats[0] rfl (hb 0) (catalog 0) (hadd 0)
    as ⟨result, s0, hr, hl, hh, hlib, hg, hboard⟩
  simp only [hr, fields]
  step as ⟨next, hnext⟩
  have hn : next = 1#usize := by scalar_tac
  subst next
  change Game.damage_target_loop0 {g with seats := g.seats.set 0#usize s0} amount id 1#usize ⦃ r => _ ⦄
  step with second_seat {g with seats := g.seats.set 0#usize s0} amount id
    (by simpa [Array.set_val_eq] using hb 1)
    (by simpa [Array.set_val_eq] using catalog 1)
    (by simpa [Array.set_val_eq] using hadd 1) as ⟨r, s1, he, hseat⟩
  refine ⟨s0, s1, he, ⟨hl, hh, hlib, hg, hboard⟩, ?_⟩
  simpa [Array.set_val_eq] using hseat

/-- Legal creature-target damage is the checked two-seat scan. -/
@[step] theorem creature (g : Game) (amount : U16) (id : U8)
    (legal : Game.target_legal g (.Creature id) = .ok true)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (catalog : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (hadd : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      p.id = id → p.damage.val + amount.val ≤ 65535) :
    Game.damage_target g (.Creature id) amount ⦃ r =>
      ∃ s0 s1, r = {g with seats := (g.seats.set 0#usize s0).set 1#usize s1} ∧
        SeatEffect g.seats[0] s0 id amount ∧ SeatEffect g.seats[1] s1 id amount ⦄ := by
  simp only [Game.damage_target, legal, bind_ok, ↓reduceIte]
  exact both_seats g amount id hb catalog hadd

def Effect (g : Game) (target : Target) (amount : U16) (r : Game) : Prop :=
  match target with
  | .Player p => ∃ life,
      life.val = (TwoDeck.atPlayer g.seats (TwoDeck.player p)).life.val - amount.val ∧
      r = {g with seats := g.seats.set (match p with | .One => 0#usize | .Two => 1#usize) {TwoDeck.atPlayer g.seats (TwoDeck.player p) with life := life}}
  | .Creature id =>
      if InteractionTargets.legal g target then
        ∃ s0 s1, r = {g with seats := (g.seats.set 0#usize s0).set 1#usize s1} ∧
          SeatEffect g.seats[0] s0 id amount ∧ SeatEffect g.seats[1] s1 id amount
      else r = g

/-- Total correspondence for the actual target-damage operation, including
    illegal-target no-op and player life truncation. -/
@[step] theorem damage (g : Game) (target : Target) (amount : U16)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (hu : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (hadd : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      p.damage.val + amount.val ≤ 65535) :
    Game.damage_target g target amount ⦃ r => Effect g target amount r ⦄ := by
  cases target with
  | Player p => exact InteractionTargets.player_damage g p amount
  | Creature id =>
    unfold Game.damage_target
    step with InteractionTargets.legal_refines g (.Creature id) hb hc hu as ⟨b, hb'⟩
    simp only [hb']
    by_cases hlegal : InteractionTargets.legal g (.Creature id) = true
    · simp only [hlegal, ↓reduceIte]
      step with both_seats g amount id hb (fun i p hp => by have := hc i p hp; omega) (fun i p hp _ => hadd i p hp)
        as ⟨r, s0, s1, hr, h0, h1⟩
      simp only [Effect, hlegal, ↓reduceIte]
      exact ⟨s0, s1, hr, h0, h1⟩
    · have hf : InteractionTargets.legal g (.Creature id) = false := by cases h : InteractionTargets.legal g (.Creature id) <;> simp_all
      simp [hf, Effect]

theorem seat_origin (before after : Seat) (id : U8) (amount : U16)
    (h : SeatEffect before after id amount) (p : Permanent) (hp : p ∈ after.board.val) :
    ∃ old ∈ before.board.val, marked id amount old = TwoDeck.permanent p := by
  have hm : TwoDeck.permanent p ∈ after.board.val.map TwoDeck.permanent := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [h.2.2.2.2] at hm
  exact List.mem_map.mp hm

/-- Damage preserves the catalog/identity conditions needed to recheck the
    next target; damage does not perform intervening lethal removal. -/
theorem seat_preserves (before after : Seat) (id : U8) (amount : U16)
    (h : SeatEffect before after id amount)
    (hc : ∀ p ∈ before.board.val, p.card.val < 52)
    (hi : ∀ p ∈ before.board.val, p.id.val < 80)
    (hu : ∀ p ∈ before.board.val, ∀ q ∈ before.board.val, p.id = q.id → p = q) :
    after.board.length = before.board.length ∧
      (∀ p ∈ after.board.val, p.card.val < 52) ∧
      (∀ p ∈ after.board.val, p.id.val < 80) ∧
      (∀ p ∈ after.board.val, ∀ q ∈ after.board.val, p.id = q.id → p = q) := by
  have length := congrArg List.length h.2.2.2.2
  simp only [List.length_map] at length
  refine ⟨length, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨old, hold, he⟩ := seat_origin before after id amount h p hp
    have card := congrArg TwoDeck.Permanent.card he
    simp only [marked, TwoDeck.permanent] at card
    rw [← card]
    exact hc old hold
  · intro p hp
    obtain ⟨old, hold, he⟩ := seat_origin before after id amount h p hp
    have ident := congrArg TwoDeck.Permanent.id he
    simp only [marked, TwoDeck.permanent] at ident
    rw [← ident]
    exact hi old hold
  · intro p hp q hq hid
    obtain ⟨oldp, hmemP, heP⟩ := seat_origin before after id amount h p hp
    obtain ⟨oldq, hmemQ, heQ⟩ := seat_origin before after id amount h q hq
    have ip := congrArg TwoDeck.Permanent.id heP
    have iq := congrArg TwoDeck.Permanent.id heQ
    have same : oldp.id = oldq.id := by
      simp only [marked, TwoDeck.permanent] at ip iq
      scalar_tac
    have sameOld := hu oldp hmemP oldq hmemQ same
    apply CombatMark.permanent_injective
    rw [← heP, ← heQ, sameOld]

end InteractionCreatureTargets
