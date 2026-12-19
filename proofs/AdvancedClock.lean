import AdvancedPreservation

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedClock
open AdvancedResolve AdvancedPreservation

/-- Credits already possible in the current turn. A pending normal damage step
    after an early step has consumed at most half the turn's combat allowance. -/
def allowance (phase : Phase) (first : Bool) (early : List U8) : Nat :=
  match phase with
  | .Main2 | .Cleanup => 400
  | .Damage => if !first && !early.isEmpty then 200 else 0
  | _ => 0

def ceiling (g : Game) : Nat := 20 + 400*(g.turn.val-1) + allowance g.phase g.first_damage_step g.early_participants.val

def LifeValid (g : Game) : Prop := ∀ p, (seatAt g p).life.val ≤ ceiling g

theorem allowance_bound (p : Phase) (first : Bool) (early : List U8) : allowance p first early ≤ 400 := by
  cases p <;> simp [allowance] <;> split <;> omega

theorem ceiling_bound (g : Game) (ht : 1 ≤ g.turn.val) : ceiling g ≤ 20 + 400*g.turn.val := by
  have h := allowance_bound g.phase g.first_damage_step g.early_participants.val
  unfold ceiling
  omega

theorem initial (g : Game) (hl : ∀ p, (seatAt g p).life.val = 20) : LifeValid g := by
  intro p
  rw [hl p]
  unfold ceiling
  omega

def finish (g : Game) : Game :=
  {g with phase := .Main2, combat := alloc.vec.Vec.new Combat,
          first_damage_step := false, early_participants := alloc.vec.Vec.new U8}

def nextStep (g : Game) : Game := {g with first_damage_step := false}

theorem effect_frames {g r : Game} (h : Effect g r) :
    r.turn = g.turn ∧ r.phase = g.phase ∧ r.first_damage_step = g.first_damage_step ∧
      r.early_participants = g.early_participants ∧ r.active = g.active := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  simp

/-- The first step's checked life growth fits the normal-step pending boundary. -/
theorem early_preserves {g r : Game} (h : Effect g r) (hv : LifeValid g)
    (hp : g.phase = .Damage) (hf : g.first_damage_step = true)
    (he : g.early_participants.val ≠ [])
    (hg : ∀ p, (seatAt r p).life.val ≤ (seatAt g p).life.val + 200) :
    LifeValid (nextStep r) := by
  obtain ⟨ht,hphase,hfirst,hearly,_⟩ := effect_frames h
  intro p
  have hbefore := hv p
  have hafter := hg p
  simp [ceiling, allowance, hp, hf] at hbefore
  change (seatAt r p).life.val ≤ ceiling (nextStep r)
  simp [ceiling, nextStep, allowance, hphase, hp, hearly, ht, he]
  omega

/-- Finishing a normal step fits the full current-turn allowance. -/
theorem normal_preserves {g r : Game} (h : Effect g r) (hv : LifeValid g)
    (hp : g.phase = .Damage) (hf : g.first_damage_step = false)
    (hg : ∀ p, (seatAt r p).life.val ≤ (seatAt g p).life.val + 200) :
    LifeValid (finish r) := by
  have ht := (effect_frames h).1
  intro p
  have hbefore := hv p
  have hafter := hg p
  have ha : allowance g.phase g.first_damage_step g.early_participants.val ≤ 200 := by
    simp only [hp, hf, allowance, Bool.not_false, Bool.true_and]
    split <;> omega
  change (seatAt r p).life.val ≤ ceiling (finish r)
  simp only [ceiling, finish, allowance, ht]
  unfold ceiling at hbefore
  omega

/-- Lethal early damage ends combat immediately, using no normal-step credit. -/
theorem early_finish_preserves {g r : Game} (h : Effect g r) (hv : LifeValid g)
    (hp : g.phase = .Damage) (hf : g.first_damage_step = true)
    (hg : ∀ p, (seatAt r p).life.val ≤ (seatAt g p).life.val + 200) :
    LifeValid (finish r) := by
  have ht := (effect_frames h).1
  intro p
  have hbefore := hv p
  have hafter := hg p
  simp [ceiling, allowance, hp, hf] at hbefore
  change (seatAt r p).life.val ≤ ceiling (finish r)
  simp only [ceiling, finish, allowance, ht]
  omega

theorem life_domain (g : Game) (h : LifeValid g) (ht : 1 ≤ g.turn.val) (hmax : g.turn.val ≤ 83) :
    ∀ p, (seatAt g p).life.val ≤ 40000 := by
  intro p
  have hl := h p
  have hc := ceiling_bound g ht
  omega

theorem combat_frame {g r : Game} (he : r = {g with combat := r.combat}) (h : LifeValid g) : LifeValid r := by
  rw [he]
  exact h

/-- Cleanup's increment moves the already available combat credit into the
    completed-turn allowance; land/spell phases do not invent life gains. -/
theorem cleanup_ceiling (g r : Game) (hp : g.phase = .Cleanup)
    (hrp : r.phase = .Main1) (ht : r.turn.val = g.turn.val + 1)
    (hg : 1 ≤ g.turn.val) : ceiling g ≤ ceiling r := by
  simp [ceiling, allowance, hp, hrp, ht]
  omega

/-- The global clock retains completed damage credit during response windows. -/
def windowCeiling (g : Game) : Nat :=
  match g.priority_point with
  | some .AfterDamage | some .EndCombat => 20 + 400 * (g.turn.val - 1) + 400
  | _ => ceiling g

def WindowValid (g : Game) : Prop := ∀ p, (seatAt g p).life.val ≤ windowCeiling g

theorem window_decision (g : Game) (point : g.priority_point = none)
    (h : WindowValid g) : LifeValid g := by
  intro p
  simpa only [windowCeiling, point] using h p

theorem window_ceiling_abstract (g : Game) : windowCeiling g = TwoDeck.lifeCeiling (TwoDeck.abstract g) := by
  cases point : g.priority_point with
  | none =>
    cases phase : g.phase <;>
      simp [windowCeiling, ceiling, allowance, TwoDeck.lifeCeiling, TwoDeck.combatAllowance,
        TwoDeck.abstract, TwoDeck.phase, point, phase]
  | some p =>
    cases p <;> cases phase : g.phase <;>
      simp [windowCeiling, ceiling, allowance, TwoDeck.lifeCeiling, TwoDeck.combatAllowance,
        TwoDeck.abstract, TwoDeck.phase, TwoDeck.priorityPoint, point, phase]

theorem ceiling_abstract (g : Game) (point : g.priority_point = none) :
    ceiling g = TwoDeck.lifeCeiling (TwoDeck.abstract g) := by
  simpa only [windowCeiling, point] using window_ceiling_abstract g

theorem abstract_clock (g : Game) :
    TwoDeck.LifeClock (TwoDeck.abstract g) ↔
      WindowValid g ∧ (g.first_damage_step = true → g.early_participants.val ≠ []) := by
  change ((∀ p, (TwoDeck.seat (TwoDeck.atPlayer g.seats p)).life ≤
    TwoDeck.lifeCeiling (TwoDeck.abstract g)) ∧
    (g.first_damage_step = true → (g.early_participants.val.map (fun x => x.val)) ≠ [])) ↔ _
  rw [← window_ceiling_abstract]
  constructor
  · rintro ⟨hl,hf⟩
    refine ⟨?_, ?_⟩
    · intro p
      cases p
      · exact hl .one
      · exact hl .two
    · intro ht he
      exact hf ht (by rw [he]; rfl)
  · rintro ⟨hl,hf⟩
    refine ⟨?_, ?_⟩
    · intro p
      cases p
      · exact hl .One
      · exact hl .Two
    · intro ht he
      exact hf ht (List.map_eq_nil_iff.mp he)

end AdvancedClock
