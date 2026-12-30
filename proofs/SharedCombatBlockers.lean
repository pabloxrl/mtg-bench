import SharedCombatEvents
import SharedLookup

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatBlockers
noncomputable section
open AdvancedLedger AdvancedEvents AdvancedSurvivors
open SharedCombatEvents (keys)

structure Domain (g : Game) : Prop where
  boards : ∀ p, (board g p).length ≤ 240
  unique : ∀ p, ∀ a ∈ (board g p).val, ∀ b ∈ (board g p).val, a.id = b.id → a = b
  cards : ∀ p, ∀ a ∈ (board g p).val, a.card.val < 60
  powerBounds : ∀ p, ∀ a ∈ (board g p).val, PermanentPower.Bounds a
  powerMax : ∀ p, ∀ a ∈ (board g p).val, (PermanentPower.effective a).toNat ≤ 41
  ids : ∀ p, ∀ a ∈ (board g p).val, a.id.val < 240

def events (g : Game) (c : Combat) (a : Permanent) (n : Nat) : List Event :=
  (List.range n).flatMap (SharedCombatEvents.blockerEvents g c a)

theorem events_succ (g : Game) (c : Combat) (a : Permanent) (n : Nat) :
    events g c a (n+1) = events g c a n ++ SharedCombatEvents.blockerEvents g c a n := by
  simp [events, List.range_succ]
@[step] theorem blockers (g : Game) (h : Domain g) (c : Combat) (a : Permanent)
    (ha : a.card.val < 60) (hid : a.id.val < 240)
    (hl : c.blockers.length ≤ 240) (he : c.assigned.length = c.blockers.length)
    (hs : ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 41)
    (initial : DamageLedger) (b : Nat) (hb : Bounded (abstract initial) b) (hbmax : b ≤ 45000) :
    Game.resolve_damage_step_loop0_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
      g.mulligans g.bottom g.outcome initial
      (match g.active with | .One => 0#usize | .Two => 1#usize)
      (match Foundation.other g.active with | .One => 0#usize | .Two => 1#usize)
      c.blockers c.assigned a (keys a)
      (AdvancedParticipation.eligible g a) 0#usize ⦃ r =>
      abstract r = record (abstract initial) (events g c a c.blockers.length) ∧
      Bounded (abstract r) (b + 82*c.blockers.length) ⦄ := by
  let active : Usize := match g.active with | .One => 0#usize | .Two => 1#usize
  let defender : Usize := match Foundation.other g.active with | .One => 0#usize | .Two => 1#usize
  have hac : active.val < 2 := by unfold active; cases g.active <;> decide
  have hdc : defender.val < 2 := by unfold defender; cases g.active <;> decide
  have hacval : active.val = index g.active := by unfold active; cases g.active <;> rfl
  have hdcval : defender.val = index (Foundation.other g.active) := by unfold defender; cases g.active <;> rfl
  dsimp only [active] at hacval
  dsimp only [defender] at hdcval
  unfold Game.resolve_damage_step_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => c.blockers.length - x.2.2.val)
    (fun x => x.2.1 = a ∧ x.2.2.val ≤ c.blockers.length ∧
      abstract x.1 = record (abstract initial) (events g c a x.2.2.val) ∧
      Bounded (abstract x.1) (b + 82*x.2.2.val))
  · rintro ⟨ledger,carried,j⟩ ⟨hcarried,hj,hledger,hbound⟩
    dsimp only at hcarried
    subst carried
    dsimp only at hj hledger hbound
    unfold Game.resolve_damage_step_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len c.blockers
    · have hidx : j.val < c.blockers.val.length := by scalar_tac
      have haidx : j.val < c.assigned.val.length := by scalar_tac
      have hj40 : j.val < 240 := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [Foundation.player_other_refines]
      simp only [bind_ok]
      step as ⟨id, heid⟩
      step with SharedLookup.permanent_total g (Foundation.other g.active) id
        (h.boards _) (h.unique _) as ⟨found,hfound⟩
      simp only [hfound]
      cases hf : (board g (Foundation.other g.active)).val.find? (fun p => p.id == id) with
      | none =>
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == id) = none from hf, bind_ok]
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac, ?_, bounded_mono hbound (by omega), by scalar_tac⟩
        simp [hn, events_succ, SharedCombatEvents.blockerEvents, getElem!_pos, hidx, ← heid, hf, record, hledger]
      | some p =>
        have hp : p ∈ (board g (Foundation.other g.active)).val := List.mem_of_find?_eq_some hf
        have hpc := h.cards _ p hp
        have hpid := h.ids _ p hp
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == id) = some p from hf, bind_ok]
        by_cases hea : AdvancedParticipation.eligible g a = true
        · simp only [hea, ↓reduceIte]
          step as ⟨amount,hamount⟩
          have hamax : amount.val ≤ 41 := by simpa [hamount] using hs j.val haidx
          rw [InteractionCreatureDamage.prevention p amount hpc]
          have reducedA := InteractionCreatureDamage.dealt_bound p amount
          simp only [bind_ok]
          step with SharedCombatDamage.creature ledger active p.id (keys a) (InteractionCreatureDamage.dealt p amount)
            (b + 82*j.val) hac hpid hbound (by omega) as ⟨afterA,hafterA,hboundA⟩
          simp (config := { failIfUnchanged := false }) only [SharedCombatParticipation.deals_damage g p hpc, bind_ok]
          by_cases heb : AdvancedParticipation.eligible g p = true
          · simp only [heb, ↓reduceIte]
            step with PermanentPower.combat p hpc (h.powerBounds _ p hp) as ⟨power,hpowerValue⟩
            rw [PermanentKeywords.expanded_refines p hpc]
            have effectiveBound : power.val ≤ 41 := by rw [hpowerValue]; exact h.powerMax _ p hp
            simp only [bind_ok]
            rw [InteractionCreatureDamage.prevention a power ha]
            have reducedB := InteractionCreatureDamage.dealt_bound a power
            simp only [bind_ok]
            step with SharedCombatDamage.creature afterA defender a.id (SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants) (InteractionCreatureDamage.dealt a power)
              (b + 82*j.val + (InteractionCreatureDamage.dealt p amount).val) hdc hid hboundA (by omega) as ⟨afterB,hafterB,hboundB⟩
            step as ⟨next,hn⟩
            refine ⟨by scalar_tac, ?_, bounded_mono hboundB (by omega), by scalar_tac⟩
            simp [hn, events_succ, record, List.foldl_append, SharedCombatEvents.blockerEvents, getElem!_pos, hidx, haidx,
              ← heid, hf, hea, heb, applyEvent, hafterB, hafterA, hledger, SharedCombatEvents.keys, SharedCombatEvents.dealt_value,
              hacval, hdcval, hamount, hpowerValue]
          · simp only [heb, Bool.false_eq_true, ↓reduceIte, bind_ok]
            step as ⟨next,hn⟩
            refine ⟨by scalar_tac, ?_, bounded_mono hboundA (by omega), by scalar_tac⟩
            simp [hn, events_succ, record, List.foldl_append, SharedCombatEvents.blockerEvents, getElem!_pos, hidx, haidx,
              ← heid, hf, hea, heb, applyEvent, hafterA, hledger, SharedCombatEvents.keys, SharedCombatEvents.dealt_value, hacval, hamount]
        · simp only [hea, Bool.false_eq_true, ↓reduceIte, bind_ok]
          change (do
            let (updated, carried) ← (do
              let deals ← Game.deals_damage g p
              if deals then do
                let power ← Permanent.combat_power p
                let keys ← Permanent.keywords p
                let dealt ← Permanent.damage_after_prevention a power
                let result ← DamageLedger.creature ledger defender a.id keys dealt
                .ok (result, a)
              else .ok (ledger, a))
            let next ← j + 1#usize
            .ok (ControlFlow.cont (updated, carried, next))) ⦃ r => _ ⦄
          rw [SharedCombatParticipation.deals_damage g p hpc]
          simp only [bind_ok]
          by_cases heb : AdvancedParticipation.eligible g p = true
          · simp only [heb, ↓reduceIte]
            step with PermanentPower.combat p hpc (h.powerBounds _ p hp) as ⟨power,hpowerValue⟩
            rw [PermanentKeywords.expanded_refines p hpc]
            have effectiveBound : power.val ≤ 41 := by rw [hpowerValue]; exact h.powerMax _ p hp
            simp only [bind_ok]
            rw [InteractionCreatureDamage.prevention a power ha]
            have reducedB := InteractionCreatureDamage.dealt_bound a power
            simp only [bind_ok]
            step with SharedCombatDamage.creature ledger defender a.id (SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants) (InteractionCreatureDamage.dealt a power)
              (b + 82*j.val) hdc hid hbound (by omega) as ⟨afterB,hafterB,hboundB⟩
            step as ⟨next,hn⟩
            refine ⟨by scalar_tac, ?_, bounded_mono hboundB (by omega), by scalar_tac⟩
            simp [hn, events_succ, record, List.foldl_append, SharedCombatEvents.blockerEvents, getElem!_pos, hidx,
              ← heid, hf, hea, heb, applyEvent, hafterB, hledger, SharedCombatEvents.keys, SharedCombatEvents.dealt_value, hdcval, hpowerValue]
          · simp only [heb, Bool.false_eq_true, ↓reduceIte, bind_ok]
            step as ⟨next,hn⟩
            refine ⟨by scalar_tac, ?_, bounded_mono hbound (by omega), by scalar_tac⟩
            simp [hn, events_succ, record, List.foldl_append, SharedCombatEvents.blockerEvents, getElem!_pos, hidx,
              ← heid, hf, hea, heb, applyEvent, hledger]
    · have hend : j.val = c.blockers.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨by simpa [hend] using hledger, by simpa [hend] using hbound⟩
  · exact ⟨rfl, by simp, by simp [events, record], by simpa using hb⟩

#print axioms blockers
end
end SharedCombatBlockers
