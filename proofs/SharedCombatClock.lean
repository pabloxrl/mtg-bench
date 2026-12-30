import SharedCombatResolve

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatClock
open AdvancedResolve (seatAt)
open SharedCombatResolve (Effect)

/-- Credits already possible in the current turn. A pending normal damage step
    after an early step has consumed at most half the turn's combat allowance. -/
def allowance (phase : Phase) (first : Bool) (early : List U8) : Nat :=
  match phase with
  | .Main2 | .Cleanup => 428
  | .Damage => if !first && !early.isEmpty then 214 else 0
  | _ => 0

def ceiling (g : Game) : Nat := 20 + 428*(g.turn.val-1) + allowance g.phase g.first_damage_step g.early_participants.val

def LifeValid (g : Game) : Prop := ∀ p, (seatAt g p).life.val ≤ ceiling g

theorem allowance_bound (p : Phase) (first : Bool) (early : List U8) : allowance p first early ≤ 428 := by
  cases p <;> simp [allowance] <;> split <;> omega

theorem ceiling_bound (g : Game) (ht : 1 ≤ g.turn.val) : ceiling g ≤ 20 + 428*g.turn.val := by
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
  obtain ⟨ledger,al,dl,m0,m1,cleared,_,_,_,_,_,removed,state⟩ := h
  obtain ⟨batch,s0,s1,pending,h0,h1,frame⟩ := removed
  rw [state]
  split_ifs <;> rw [frame] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The expanded extracted ledger bounds each player's actual lifelink
increase independently of damage prevented at another recipient. -/
theorem growth (g r : Game) (domain : SharedCombatResolve.Domain g) (effect : Effect g r) :
    ∀ player, (seatAt r player).life.val ≤ (seatAt g player).life.val + 214 := by
  obtain ⟨ledger,al,dl,m0,m1,cleared,recorded,activeLife,defenderLife,hm0,hm1,removed,state⟩ := effect
  have gains : ∀ player, (ledger.gain.val[AdvancedEvents.index player]!).val ≤ 214 := by
    intro player
    have bound := SharedCombatBudget.gain_bound g domain.attackers domain.blockers domain.powers domain.assignedPower player
    rw [← recorded] at bound
    have inside : AdvancedEvents.index player < ledger.gain.val.length := by
      cases player <;> simp [AdvancedEvents.index]
    simpa [AdvancedLedger.abstract,List.getElem?_eq_getElem inside] using bound
  have ga := gains g.active
  have gd := gains (Foundation.other g.active)
  obtain ⟨batch,s0,s1,pending,h0,h1,frame⟩ := removed
  rw [state]
  split_ifs <;> rw [frame] <;> intro player
  all_goals cases player <;> cases act : g.active
  all_goals
    simp [AdvancedResolve.seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
      h0.1,h1.1,hm0.life,hm1.life,AdvancedResolve.hurtSeats,AdvancedResolve.credited,
      AdvancedResolve.idx,Foundation.other,AdvancedEvents.index,act] at ga gd activeLife defenderLife ⊢
  all_goals omega

/-- The first step's checked life growth fits the normal-step pending boundary. -/
theorem early_preserves {g r : Game} (h : Effect g r) (hv : LifeValid g)
    (hp : g.phase = .Damage) (hf : g.first_damage_step = true)
    (he : g.early_participants.val ≠ [])
    (hg : ∀ p, (seatAt r p).life.val ≤ (seatAt g p).life.val + 214) :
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
    (hg : ∀ p, (seatAt r p).life.val ≤ (seatAt g p).life.val + 214) :
    LifeValid (finish r) := by
  have ht := (effect_frames h).1
  intro p
  have hbefore := hv p
  have hafter := hg p
  have ha : allowance g.phase g.first_damage_step g.early_participants.val ≤ 214 := by
    simp only [hp, hf, allowance, Bool.not_false, Bool.true_and]
    split <;> omega
  change (seatAt r p).life.val ≤ ceiling (finish r)
  simp only [ceiling, finish, allowance, ht]
  unfold ceiling at hbefore
  omega

/-- Lethal early damage ends combat immediately, using no normal-step credit. -/
theorem early_finish_preserves {g r : Game} (h : Effect g r) (hv : LifeValid g)
    (hp : g.phase = .Damage) (hf : g.first_damage_step = true)
    (hg : ∀ p, (seatAt r p).life.val ≤ (seatAt g p).life.val + 214) :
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
  | some .AfterDamage | some .EndCombat => 20 + 428 * (g.turn.val - 1) + 428
  | _ => ceiling g

def WindowValid (g : Game) : Prop := ∀ p, (seatAt g p).life.val ≤ windowCeiling g

theorem window_decision (g : Game) (point : g.priority_point = none)
    (h : WindowValid g) : LifeValid g := by
  intro p
  simpa only [windowCeiling, point] using h p

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => WindowValid g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h player
  have life : (seatAt g player).life.val = 20 := by
    cases player
    · exact (h.seats 0).life
    · exact (h.seats 1).life
  rw [life]
  unfold windowCeiling
  split <;> (try unfold ceiling) <;> omega

#print axioms growth
#print axioms initialized
#print axioms life_domain
#print axioms early_preserves
#print axioms normal_preserves
#print axioms early_finish_preserves
end SharedCombatClock
