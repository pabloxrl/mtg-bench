import TriggerCatalog
import SpellCharacteristics

open Aeneas Aeneas.Std mtg_engine

namespace TriggerLegacyDeaths
open Mana

def fields (g : Game) :=
  (g.seats, g.active, g.actor, g.turn, g.phase, g.rng, g.next_id,
    g.land_played, g.priority_point, g.mana, g.stack, g.triggers, g.priority, g.combat,
    g.first_damage_step, g.early_participants, g.kept, g.declarations,
    g.mulligans, g.bottom, g.outcome)

/-- The event scan preserves previously supported boards and their pending
batch. Its arithmetic and identity conditions are the existing removal domain. -/
@[step] theorem scan (g : Game) (dt : Array Bool 240#usize) (seat : Usize)
    (controller : Player) (hs : seat.val < 2) (s : Seat)
    (atSeat : g.seats.val[seat.val]'(by simpa using hs) = s)
    (hb : s.board.length < Usize.max)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52)
    (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      ∃ toughness, Permanent.lethal_toughness p = .ok toughness) :
    triggers.Game.remove_lethal_with_triggers_loop0_loop0 g dt seat controller 0#usize
      ⦃ r => r = fields g ⦄ := by
  unfold triggers.Game.remove_lethal_with_triggers_loop0_loop0
  apply loop.spec_decr_nat (fun x => s.board.length - x.2.val)
    (fun x => x.1 = g ∧ x.2.val ≤ s.board.length)
  · rintro ⟨game, i⟩ ⟨rfl, bound⟩
    unfold triggers.Game.remove_lethal_with_triggers_loop0_loop0.body
    step as ⟨actual, actual_eq⟩
    have he : actual = s := actual_eq.trans atSeat
    subst actual
    rw [he]
    by_cases hlt : i < alloc.vec.Vec.len s.board
    · have hidx : i.val < s.board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have member : p ∈ s.board.val := by rw [hp]; exact List.getElem_mem _
      have card := hc p member
      have id := hi p member
      have tough := ht p member
      rw [clone_permanent]
      simp only [bind_ok]
      rw [permanent_land_refines p card]
      simp only [bind_ok]
      split_ifs
      all_goals try
        obtain ⟨toughness, evaluated⟩ := tough
        rw [evaluated]
        simp only [bind_ok]
        rw [Foundation.engine_lethal_refines]
        simp only [bind_ok, MtgSpec.lethal]
        split_ifs
      all_goals try (
        step with UScalar.cast_inBounds_spec
        step
        split_ifs)
      all_goals try split_ifs
      all_goals simp only [TriggerCatalog.capture_unchanged _ _ _ _ _ card, bind_ok]
      all_goals step
      all_goals simp_all
      all_goals scalar_tac
    · simp [hlt, fields]
  · simp

/-- Scanning both players before removal is a stutter for the old catalog.
The original removal pass can therefore be reused without dropping events
from any newly admitted trigger definition. -/
@[step] theorem scan_all (g : Game) (dt : Array Bool 240#usize)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (hi : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.id.val < 80)
    (ht : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∃ toughness, Permanent.lethal_toughness p = .ok toughness) :
    triggers.Game.remove_lethal_with_triggers_loop0 g dt 0#usize ⦃ next => next = g ⦄ := by
  unfold triggers.Game.remove_lethal_with_triggers_loop0
  apply loop.spec_decr_nat (fun x => 2 - x.2.val)
    (fun x => x.1 = g ∧ x.2.val ≤ 2)
  · rintro ⟨game, seat⟩ ⟨rfl, bound⟩
    unfold triggers.Game.remove_lethal_with_triggers_loop0.body
    by_cases hlt : seat < 2#usize
    · have hseat : seat.val < 2 := by scalar_tac
      have board := hb ⟨seat.val, hseat⟩
      have lookup (controller : Player) :
          triggers.Game.remove_lethal_with_triggers_loop0_loop0 game dt seat controller 0#usize =
            .ok (fields game) := by
        have checked := scan game dt seat controller hseat
          (game.seats[seat.val]'(by simpa using hseat)) rfl
          (by scalar_tac) (hc ⟨seat.val, hseat⟩) (hi ⟨seat.val, hseat⟩)
          (ht ⟨seat.val, hseat⟩)
        cases result : triggers.Game.remove_lethal_with_triggers_loop0_loop0
          game dt seat controller 0#usize using Result.cases <;> simp_all
      simp only [hlt, ↓reduceIte]
      split_ifs
      all_goals
        simp only [lookup, fields, bind_ok]
        step
        simp_all
      all_goals omega
    · simp [hlt]
  · simp

private theorem index_eq (a : Array Seat 2#usize) (i : Usize) (hi : i.val < 2) :
    Array.index_mut_usize a i = .ok (a.val[i.val]'(by simpa using hi), a.set i) := by
  have checked := Array.index_mut_usize_spec a i (by simpa using hi)
  cases result : Array.index_mut_usize a i using Result.cases <;> simp_all [WP.uncurry']
  apply Prod.ext <;> simp_all

/-- Existing-catalog death capture is a stutter before the original removal pass. -/
theorem removal_eq (g : Game) (dt : Array Bool 240#usize)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (hi : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.id.val < 80)
    (ht : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∃ toughness, Permanent.lethal_toughness p = .ok toughness) :
    triggers.Game.remove_lethal_with_triggers g dt = (do
      let s0 ← Seat.remove_lethal g.seats.val[0] dt
      let s1 ← Seat.remove_lethal (g.seats.set 0#usize s0).val[1] dt
      .ok {g with seats := (g.seats.set 0#usize s0).set 1#usize s1}) := by
  have checked := scan_all g dt hb hc hi ht
  have scan : triggers.Game.remove_lethal_with_triggers_loop0 g dt 0#usize = .ok g := by
    cases result : triggers.Game.remove_lethal_with_triggers_loop0 g dt 0#usize
      using Result.cases <;> simp_all
  simp only [triggers.Game.remove_lethal_with_triggers, scan, bind_ok,
    index_eq _ 0#usize (by scalar_tac), index_eq _ 1#usize (by scalar_tac)]
  rfl

end TriggerLegacyDeaths
