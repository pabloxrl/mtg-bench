import SharedCombatBlockers
import SharedGrant

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatAccumulate
noncomputable section
open AdvancedLedger AdvancedEvents AdvancedSurvivors
open SharedCombatEvents (keys)
open SharedCombatBlockers (Domain events blockers)

def playerAmount (g : Game) (c : Combat) (a : Permanent) : Nat :=
  if c.blockers.val.isEmpty then
    if !c.blocked || ((keys a).trample || SharedGrant.available g a.card) then
      (PermanentPower.effective a).toNat else 0
  else c.assigned_player.val

def combatEvents (g : Game) (c : Combat) : List Event :=
  match (board g g.active).val.find? (fun p => p.id == c.attacker) with
  | none => []
  | some a =>
    (if AdvancedParticipation.eligible g a then
      [.player (index g.active) (keys a).lifelink (playerAmount g c a)] else []) ++
    events g c a c.blockers.length

def allEvents (g : Game) (n : Nat) : List Event :=
  (g.combat.val.take n).flatMap (combatEvents g)

theorem allEvents_succ (g : Game) (n : Nat) (hn : n < g.combat.val.length) :
    allEvents g (n+1) = allEvents g n ++ combatEvents g g.combat.val[n] := by
  simp only [allEvents, List.take_add_one, List.getElem?_eq_getElem hn,
    Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

@[step] theorem player_damage (g : Game) (c : Combat) (a : Permanent)
    (power : U16) (hp : power.val = (PermanentPower.effective a).toNat) :
    Combat.player_damage c power ((keys a).trample || SharedGrant.available g a.card)
      ⦃ r => r.val = playerAmount g c a ⦄ := by
  unfold Combat.player_damage
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  cases he : c.blockers.val.isEmpty <;>
    cases hc : c.blocked <;>
    cases ht : ((keys a).trample || SharedGrant.available g a.card) <;>
    simp_all [playerAmount]

theorem playerAmount_bound (g : Game) (c : Combat) (a : Permanent)
    (budget : (PermanentPower.effective a).toNat ≤ 41)
    (hc : c.assigned_player.val ≤ 41) : playerAmount g c a ≤ 41 := by
  unfold playerAmount
  split <;> (try split_ifs) <;> omega

@[step] theorem effective_trample (g : Game) (a : Permanent) (ha : a.card.val < 60)
    (hc : ∀ p ∈ (board g g.active).val, p.card.val < 60) :
    (if (keys a).trample then .ok (a,true)
     else do let t ← Game.attacker_trample g a.card; .ok (a,t)) ⦃
      r => r = (a,(keys a).trample || SharedGrant.available g a.card) ⦄ := by
  cases ht : (keys a).trample
  · simp only [Bool.false_eq_true,↓reduceIte,Bool.false_or]
    step with SharedGrant.attacker_trample g a.card ha hc as ⟨t,ht⟩
    exact ht
  · simp [ht]

@[step] theorem accumulate (g : Game) (h : Domain g) (hc : g.combat.length ≤ 240)
    (costBound : ∀ n, n ≤ g.combat.length → cost (allEvents g n) ≤ 428)
    (hentries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240 ∧
      c.assigned.length = c.blockers.length ∧ c.assigned_player.val ≤ 41 ∧
      ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 41)
    (initial : DamageLedger) (hinit : Bounded (abstract initial) 0) :
    Game.resolve_damage_step_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
      g.mulligans g.bottom g.outcome initial
      (match g.active with | .One => 0#usize | .Two => 1#usize)
      (match Foundation.other g.active with | .One => 0#usize | .Two => 1#usize) 0#usize ⦃ r =>
      abstract r = record (abstract initial) (allEvents g g.combat.length) ∧
      Bounded (abstract r) 428 ⦄ := by
  have complete_bound (ledger : DamageLedger) (n : Nat) (inside : n ≤ g.combat.length)
      (exactly : abstract ledger = record (abstract initial) (allEvents g n)) : Bounded (abstract ledger) 428 := by
    rw [exactly]
    exact bounded_mono (record_bound (abstract initial) (allEvents g n) 0 hinit) (by have bound := costBound n inside; omega)
  let active : Usize := match g.active with | .One => 0#usize | .Two => 1#usize
  have hac : active.val < 2 := by unfold active; cases g.active <;> decide
  have hacval : active.val = index g.active := by unfold active; cases g.active <;> rfl
  dsimp only [active] at hacval
  unfold Game.resolve_damage_step_loop0
  apply loop.spec_decr_nat
    (fun x => g.combat.length - x.2.val)
    (fun x => x.2.val ≤ g.combat.length ∧
      abstract x.1 = record (abstract initial) (allEvents g x.2.val) ∧
      Bounded (abstract x.1) 428)
  · rintro ⟨ledger,i⟩ ⟨hi,hledger,hbound⟩
    dsimp only at hi hledger hbound
    unfold Game.resolve_damage_step_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len g.combat
    · have hidx : i.val < g.combat.val.length := by scalar_tac
      have hi24 : i.val < 240 := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c,hce⟩
      have hcm : c ∈ g.combat.val := by rw [hce]; exact List.getElem_mem _
      obtain ⟨hl,he,hface,hs⟩ := hentries c hcm
      step with CombatMenus.clone_combat c as ⟨copy,hcopy⟩
      subst copy
      step with SharedLookup.permanent_total g g.active c.attacker (h.boards _) (h.unique _) as ⟨found,hfound⟩
      simp only [hfound]
      cases hf : (board g g.active).val.find? (fun p => p.id == c.attacker) with
      | none =>
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) = none from hf, bind_ok]
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac, ?_, bounded_mono hbound (by omega), by scalar_tac⟩
        simp [hn, allEvents_succ g i.val hidx, ← hce, combatEvents, hf, record, hledger]
      | some a =>
        have ham : a ∈ (board g g.active).val := List.mem_of_find?_eq_some hf
        have ha := h.cards _ a ham
        have hid := h.ids _ a ham
        have hfa := playerAmount_bound g c a (h.powerMax _ a ham) hface
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) = some a from hf, bind_ok]
        rw [PermanentKeywords.expanded_refines a ha]
        simp only [bind_ok, SharedCombatParticipation.deals_damage g a ha]
        by_cases hea : AdvancedParticipation.eligible g a = true
        · simp only [hea, ↓reduceIte]
          step with PermanentPower.combat a ha (h.powerBounds _ a ham) as ⟨power,hpower⟩
          step with effective_trample g a ha (h.cards g.active) as ⟨pair,hpair⟩
          simp only [hpair]
          step with player_damage g c a power hpower as ⟨damage,hdamage⟩
          have hdamax : damage.val ≤ 41 := by omega
          step with player_checked ledger active (SpellCharacteristics.grants (PermanentKeywords.intrinsic a) a.temporary.grants) damage 428
            hac hbound (by omega) as ⟨afterFace,hafterFace,hboundFace⟩
          simp +zeta +iota (config := { failIfUnchanged := false }) only [Prod.casesOn, bind_ok]
          have hblock := blockers g h c a ha hid hl he hs afterFace (428 + damage.val) hboundFace (by omega)
          simp only [hea] at hblock
          step with hblock as ⟨afterCombat,hafterCombat,hboundCombat⟩
          step as ⟨next,hn⟩
          have exactly : abstract afterCombat = record (abstract initial) (allEvents g (i.val+1)) := by
            simp [ allEvents_succ g i.val hidx, ← hce, combatEvents, hf, hea,
            hafterCombat, hafterFace, hledger, record, List.foldl_append, applyEvent,
            SharedCombatEvents.keys, hacval, hdamage]
          refine ⟨by scalar_tac, ?_, complete_bound afterCombat (i.val+1) (by change i.val+1 ≤ g.combat.val.length; omega) exactly, by scalar_tac⟩
          simpa only [hn] using exactly
        · simp only [hea, Bool.false_eq_true, ↓reduceIte, bind_ok]
          have hblock := blockers g h c a ha hid hl he hs ledger 428 hbound (by omega)
          have hfalse : AdvancedParticipation.eligible g a = false := Bool.eq_false_iff.mpr hea
          simp only [hfalse] at hblock
          step with hblock as ⟨afterCombat,hafterCombat,hboundCombat⟩
          step as ⟨next,hn⟩
          have exactly : abstract afterCombat = record (abstract initial) (allEvents g (i.val+1)) := by
            simp [ allEvents_succ g i.val hidx, ← hce, combatEvents, hf, hea,
            hafterCombat, hledger, record, List.foldl_append]
          refine ⟨by scalar_tac, ?_, complete_bound afterCombat (i.val+1) (by change i.val+1 ≤ g.combat.val.length; omega) exactly, by scalar_tac⟩
          simpa only [hn] using exactly
    · have hend : i.val = g.combat.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨by simpa [hend] using hledger, by simpa [hend] using hbound⟩
  · exact ⟨by simp, by simp [allEvents, record], bounded_mono hinit (by omega)⟩

#print axioms accumulate
end
end SharedCombatAccumulate
