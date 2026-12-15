import AdvancedStepDomain
import AdvancedSurvivorBudget

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAdvance
open AdvancedResolve AdvancedClock AdvancedPreservation AdvancedStepDomain AdvancedPending AdvancedSurvivors

structure Domain (g : Game) : Prop extends toResolve : AdvancedResolve.Domain g where
  life_clock : LifeValid g
  turn_min : 1 ≤ g.turn.val
  turn_max : g.turn.val ≤ 83
  phase : g.phase = .Damage
  snapshot : g.first_damage_step = true → g.early_participants.val ≠ []
  capacity : ∀ p, (seatAt g p).graveyard.length + (seatAt g p).board.length ≤ 40
  lands_outside : ∀ player, ∀ p ∈ (board g player).val, AdvancedStepDomain.Land p → AdvancedNoncombat.Outside g p.id
  blockers_count : AdvancedBudget.blockersCount g g.combat.length ≤ 40
  allocations : ∀ c ∈ g.combat.val, c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 5

def Pruned (first second : Game) : Prop :=
  second = {nextStep first with combat := second.combat} ∧
  second.combat.val.map TwoDeck.combat = entries (nextStep first) first.combat.val

/-- Independent sequencing relation: stop for required choices, apply a complete
    simultaneous step, perform state-based removal, then request normal-step
    choices or apply the normal step. A lethal early step skips the normal step. -/
inductive Transition (g : Game) : Game → Prop where
  | pending (i : Usize) (h : Next g (some i)) : Transition g g
  | normal (first : Game) (hn : Next g none) (hf : g.first_damage_step = false)
      (he : AdvancedResolve.Effect g first) : Transition g (finish first)
  | early_terminal (first : Game) (hn : Next g none) (hf : g.first_damage_step = true)
      (he : AdvancedResolve.Effect g first) (ho : first.outcome ≠ none) : Transition g (finish first)
  | early_pending (first second : Game) (i : Usize) (hn : Next g none)
      (hf : g.first_damage_step = true) (he : AdvancedResolve.Effect g first)
      (ho : first.outcome = none) (hr : Pruned first second) (hp : Next second (some i)) : Transition g second
  | early_normal (first second last : Game) (hn : Next g none)
      (hf : g.first_damage_step = true) (he : AdvancedResolve.Effect g first)
      (ho : first.outcome = none) (hr : Pruned first second) (hp : Next second none)
      (hl : AdvancedResolve.Effect second last) : Transition g (finish last)

@[step] theorem advance (g : Game) (h : Domain g) :
    Game.advance_damage g ⦃ r => Transition g r ∧ LifeValid r ⦄ := by
  have hpending := AdvancedPending.checked g h.combat_bound (h.boards _) (h.unique _) (h.cards _)
    (fun c hc => ⟨by have he := h.entries c hc; omega, h.allocations c hc⟩)
  unfold Game.advance_damage
  step with hpending as ⟨pending,hnext⟩
  cases pending with
  | some i =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, WP.spec_ok]
    exact ⟨Transition.pending i hnext, h.life_clock⟩
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step with AdvancedResolve.resolve g h.toResolve as ⟨first,hfirst⟩
    have hframes := effect_frames hfirst
    have hfirstcombat := effect_combat hfirst
    have hgrowth := effect_gain_bound hfirst h.toResolve.toDomain h.combat_bound h.blockers_count
      (fun c hc => ⟨(h.entries c hc).2.1,h.allocations c hc⟩)
    cases hf : g.first_damage_step with
    | false =>
      have hff : first.first_damage_step = false := hframes.2.2.1.trans hf
      simp only [hff, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      simpa only [finish, hff] using
        (And.intro (Transition.normal first hnext hf hfirst)
          (normal_preserves hfirst h.life_clock h.phase hf hgrowth))
    | true =>
      have hff : first.first_damage_step = true := hframes.2.2.1.trans hf
      simp only [hff, ↓reduceIte]
      cases ho : first.outcome with
      | some outcome =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        simpa only [finish, ho] using
          (And.intro (Transition.early_terminal first hnext hf hfirst (by simp [ho]))
            (early_finish_preserves hfirst h.life_clock h.phase hf hgrowth))
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
        have hbasic := effect_basic_domain hfirst h.toResolve.toDomain
        have hretain := AdvancedSurvivors.retain (nextStep first)
          (by simpa [nextStep, hfirstcombat] using h.combat_bound)
          hbasic.boards hbasic.unique
          (by intro c hc; change c ∈ first.combat.val at hc; rw [hfirstcombat] at hc; exact (h.entries c hc).1)
        simp only [nextStep, ho] at hretain
        step with hretain as ⟨second,hframeRaw,hretainedRaw⟩
        have hframe : second = {nextStep first with combat := second.combat} := by
          simpa only [nextStep, ho] using hframeRaw
        have hretained : second.combat.val.map TwoDeck.combat = entries (nextStep first) first.combat.val := by
          simpa only [nextStep, ho] using hretainedRaw
        have hpruned : Pruned first second := ⟨hframe,hretained⟩
        obtain ⟨hdomain,hlife⟩ := second_domain h.toResolve h.life_clock h.turn_min h.turn_max h.phase hf
          (h.snapshot hf) h.capacity h.lands_outside h.blockers_count h.allocations hfirst hframe hretained
        have hbounds := retained_bounds (nextStep first) second hframe hretained
          (by simpa [nextStep, hfirstcombat] using h.combat_bound)
          (by intro c hc; change c ∈ first.combat.val at hc; rw [hfirstcombat] at hc; exact (h.entries c hc).1)
        have hzero : ∀ c ∈ second.combat.val,
            c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 5 := by
          intro c hc; obtain ⟨_,_,hp,hs⟩ := hbounds.2 c hc; omega
        step with AdvancedPending.checked second hdomain.combat_bound (hdomain.boards _) (hdomain.unique _) (hdomain.cards _)
          (fun c hc => ⟨by have he := hdomain.entries c hc; omega, hzero c hc⟩) as ⟨next,hsecond⟩
        cases next with
        | some i =>
          simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, WP.spec_ok]
          exact ⟨Transition.early_pending first second i hnext hf hfirst ho hpruned hsecond, hlife⟩
        | none =>
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          step with AdvancedResolve.resolve second hdomain as ⟨last,hlast⟩
          have hcount : AdvancedBudget.blockersCount second second.combat.length ≤ 40 := by
            have hb := AdvancedSurvivorBudget.retained_blockers (nextStep first) second hretained
            have heq : AdvancedBudget.blockersCount (nextStep first) (nextStep first).combat.length =
                AdvancedBudget.blockersCount g g.combat.length := by simp [AdvancedBudget.blockersCount, nextStep, hfirstcombat]
            rw [heq] at hb
            exact Nat.le_trans hb h.blockers_count
          have hgrowth2 := effect_gain_bound hlast hdomain.toDomain hdomain.combat_bound hcount
            (fun c hc => ⟨(hdomain.entries c hc).2.1,hzero c hc⟩)
          have hphase : second.phase = .Damage := by rw [hframe]; exact hframes.2.1.trans h.phase
          have hfalse : second.first_damage_step = false := by rw [hframe]; rfl
          exact ⟨Transition.early_normal first second last hnext hf hfirst ho hpruned hsecond hlast,
            normal_preserves hlast hlife hphase hfalse hgrowth2⟩

end AdvancedAdvance
