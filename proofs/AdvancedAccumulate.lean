import AdvancedGrant
import AdvancedEvents

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAccumulate
open AdvancedLedger AdvancedEvents AdvancedSurvivors

structure Domain (g : Game) : Prop where
  boards : ∀ p, (board g p).length ≤ 40
  unique : ∀ p, ∀ a ∈ (board g p).val, ∀ b ∈ (board g p).val, a.id = b.id → a = b
  cards : ∀ p, ∀ a ∈ (board g p).val, a.card.val < 34
  ids : ∀ p, ∀ a ∈ (board g p).val, a.id.val < 80

def events (g : Game) (c : Combat) (a : Permanent) (n : Nat) : List Event :=
  (List.range n).flatMap (blockerEvents g c a)

theorem events_succ (g : Game) (c : Combat) (a : Permanent) (n : Nat) :
    events g c a (n+1) = events g c a n ++ blockerEvents g c a n := by
  simp [events, List.range_succ]

theorem power_bound (c : cards.Card) (hc : c.val < 34) : (Mana.facts c).power.val ≤ 5 := by
  have h : ∀ i : Fin 34, (cards.CATALOG.val[i.val]!).power.val ≤ 5 := by intro i; fin_cases i <;> decide +kernel
  exact h ⟨c.val,hc⟩

@[step] theorem blockers (g : Game) (h : Domain g) (c : Combat) (a : Permanent)
    (ha : a.card.val < 34) (hid : a.id.val < 80)
    (hl : c.blockers.length ≤ 40) (he : c.assigned.length = c.blockers.length)
    (hs : ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 5)
    (initial : DamageLedger) (b : Nat) (hb : Bounded (abstract initial) b) (hbmax : b ≤ 20000) :
    Game.resolve_damage_step_loop0_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
      g.mulligans g.bottom g.outcome initial
      (match g.active with | .One => 0#usize | .Two => 1#usize)
      (match Foundation.other g.active with | .One => 0#usize | .Two => 1#usize)
      c.blockers c.assigned a.id (Keywords.characteristics a.card.val)
      (AdvancedParticipation.eligible g a) 0#usize ⦃ r =>
      abstract r = record (abstract initial) (events g c a c.blockers.length) ∧
      Bounded (abstract r) (b + 10*c.blockers.length) ⦄ := by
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
    (fun x => c.blockers.length - x.2.val)
    (fun x => x.2.val ≤ c.blockers.length ∧
      abstract x.1 = record (abstract initial) (events g c a x.2.val) ∧
      Bounded (abstract x.1) (b + 10*x.2.val))
  · rintro ⟨ledger,j⟩ ⟨hj,hledger,hbound⟩
    dsimp only at hj hledger hbound
    unfold Game.resolve_damage_step_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len c.blockers
    · have hidx : j.val < c.blockers.val.length := by scalar_tac
      have haidx : j.val < c.assigned.val.length := by scalar_tac
      have hj40 : j.val < 40 := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [Foundation.player_other_refines]
      simp only [bind_ok]
      step as ⟨id, heid⟩
      step with CombatLookup.permanent_total g (Foundation.other g.active) id
        (h.boards _) (h.unique _) as ⟨found,hfound⟩
      simp only [hfound]
      cases hf : (board g (Foundation.other g.active)).val.find? (fun p => p.id == id) with
      | none =>
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == id) = none from hf, bind_ok]
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac, ?_, bounded_mono hbound (by omega), by scalar_tac⟩
        simp [hn, events_succ, blockerEvents, getElem!_pos, hidx, ← heid, hf, record, hledger]
      | some p =>
        have hp : p ∈ (board g (Foundation.other g.active)).val := List.mem_of_find?_eq_some hf
        have hpc := h.cards _ p hp
        have hpid := h.ids _ p hp
        have hpower := power_bound p.card hpc
        have hpval := AdvancedPending.power_facts p.card hpc
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == id) = some p from hf, bind_ok]
        by_cases hea : AdvancedParticipation.eligible g a = true
        · simp only [hea, ↓reduceIte]
          step as ⟨amount,hamount⟩
          have hamax : amount.val ≤ 5 := by simpa [hamount] using hs j.val haidx
          step with creature_checked ledger active p.id (Keywords.characteristics a.card.val) amount
            (b + 10*j.val) hac hpid hbound (by omega) as ⟨afterA,hafterA,hboundA⟩
          simp (config := { failIfUnchanged := false }) only [AdvancedParticipation.deals_damage g p hpc, bind_ok]
          by_cases heb : AdvancedParticipation.eligible g p = true
          · simp only [heb, ↓reduceIte]
            rw [Mana.facts_all_refines p.card hpc, Keywords.characteristics_all_refines p.card hpc]
            simp only [bind_ok]
            step with creature_checked afterA defender a.id (Keywords.characteristics p.card.val) (Mana.facts p.card).power
              (b + 10*j.val + amount.val) hdc hid hboundA (by omega) as ⟨afterB,hafterB,hboundB⟩
            step as ⟨next,hn⟩
            refine ⟨by scalar_tac, ?_, bounded_mono hboundB (by omega), by scalar_tac⟩
            simp [hn, events_succ, record, List.foldl_append, blockerEvents, getElem!_pos, hidx, haidx,
              ← heid, hf, hea, heb, applyEvent, hafterB, hafterA, hledger, Keywords.characteristics,
              hacval, hdcval, hamount, hpval]
          · simp only [heb, Bool.false_eq_true, ↓reduceIte, bind_ok]
            step as ⟨next,hn⟩
            refine ⟨by scalar_tac, ?_, bounded_mono hboundA (by omega), by scalar_tac⟩
            simp [hn, events_succ, record, List.foldl_append, blockerEvents, getElem!_pos, hidx, haidx,
              ← heid, hf, hea, heb, applyEvent, hafterA, hledger, Keywords.characteristics, hacval, hamount]
        · simp only [hea, Bool.false_eq_true, ↓reduceIte, bind_ok]
          change (do
            let updated ← (do
              let deals ← Game.deals_damage g p
              if deals then do
                let facts ← cards.Card.facts p.card
                let keys ← cards.Card.keywords p.card
                DamageLedger.creature ledger defender a.id keys facts.power
              else .ok ledger)
            let next ← j + 1#usize
            .ok (ControlFlow.cont (updated, next))) ⦃ r => _ ⦄
          rw [AdvancedParticipation.deals_damage g p hpc]
          simp only [bind_ok]
          by_cases heb : AdvancedParticipation.eligible g p = true
          · simp only [heb, ↓reduceIte]
            rw [Mana.facts_all_refines p.card hpc, Keywords.characteristics_all_refines p.card hpc]
            simp only [bind_ok]
            step with creature_checked ledger defender a.id (Keywords.characteristics p.card.val) (Mana.facts p.card).power
              (b + 10*j.val) hdc hid hbound (by omega) as ⟨afterB,hafterB,hboundB⟩
            step as ⟨next,hn⟩
            refine ⟨by scalar_tac, ?_, bounded_mono hboundB (by omega), by scalar_tac⟩
            simp [hn, events_succ, record, List.foldl_append, blockerEvents, getElem!_pos, hidx,
              ← heid, hf, hea, heb, applyEvent, hafterB, hledger, Keywords.characteristics, hdcval, hpval]
          · simp only [heb, Bool.false_eq_true, ↓reduceIte, bind_ok]
            step as ⟨next,hn⟩
            refine ⟨by scalar_tac, ?_, bounded_mono hbound (by omega), by scalar_tac⟩
            simp [hn, events_succ, record, List.foldl_append, blockerEvents, getElem!_pos, hidx,
              ← heid, hf, hea, heb, applyEvent, hledger]
    · have hend : j.val = c.blockers.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨by simpa [hend] using hledger, by simpa [hend] using hbound⟩
  · exact ⟨by simp, by simp [events, record], by simpa using hb⟩

def playerAmount (g : Game) (c : Combat) (a : Permanent) : Nat :=
  if c.blockers.val.isEmpty then
    if !c.blocked || AdvancedGrant.available g a.card then TwoDeck.power a.card.val else 0
  else c.assigned_player.val

def combatEvents (g : Game) (c : Combat) : List Event :=
  match (board g g.active).val.find? (fun p => p.id == c.attacker) with
  | none => []
  | some a =>
    (if AdvancedParticipation.eligible g a then
      [.player (index g.active) (TwoDeck.lifelink a.card.val) (playerAmount g c a)] else []) ++
    events g c a c.blockers.length

def allEvents (g : Game) (n : Nat) : List Event :=
  (g.combat.val.take n).flatMap (combatEvents g)

theorem allEvents_succ (g : Game) (n : Nat) (hn : n < g.combat.val.length) :
    allEvents g (n+1) = allEvents g n ++ combatEvents g g.combat.val[n] := by
  simp only [allEvents, List.take_add_one, List.getElem?_eq_getElem hn,
    Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

@[step] theorem player_damage (g : Game) (c : Combat) (a : Permanent) (ha : a.card.val < 34) :
    Combat.player_damage c (Mana.facts a.card).power (AdvancedGrant.available g a.card)
      ⦃ r => r.val = playerAmount g c a ⦄ := by
  have hp := AdvancedPending.power_facts a.card ha
  unfold Combat.player_damage
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  by_cases he : c.blockers.val = []
  · have hz : c.blockers.length = 0 := by change c.blockers.val.length = 0; simp [he]
    cases hc : c.blocked <;> cases ht : AdvancedGrant.available g a.card <;>
      simp [hz, hc, Keywords.characteristics, ht, playerAmount, he, hp]
  · have hz : c.blockers.length ≠ 0 := by change c.blockers.val.length ≠ 0; simpa using he
    simp [hz, playerAmount, he]

theorem playerAmount_bound (g : Game) (c : Combat) (a : Permanent) (ha : a.card.val < 34)
    (hc : c.assigned_player.val ≤ 5) : playerAmount g c a ≤ 5 := by
  have hp := power_bound a.card ha
  rw [AdvancedPending.power_facts a.card ha] at hp
  unfold playerAmount
  split <;> (try split_ifs) <;> omega

@[step] theorem accumulate (g : Game) (h : Domain g) (hc : g.combat.length ≤ 40)
    (hentries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40 ∧
      c.assigned.length = c.blockers.length ∧ c.assigned_player.val ≤ 5 ∧
      ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 5)
    (initial : DamageLedger) (hinit : Bounded (abstract initial) 0) :
    Game.resolve_damage_step_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
      g.mulligans g.bottom g.outcome initial
      (match g.active with | .One => 0#usize | .Two => 1#usize)
      (match Foundation.other g.active with | .One => 0#usize | .Two => 1#usize) 0#usize ⦃ r =>
      abstract r = record (abstract initial) (allEvents g g.combat.length) ∧
      Bounded (abstract r) (405*g.combat.length) ⦄ := by
  let active : Usize := match g.active with | .One => 0#usize | .Two => 1#usize
  have hac : active.val < 2 := by unfold active; cases g.active <;> decide
  have hacval : active.val = index g.active := by unfold active; cases g.active <;> rfl
  dsimp only [active] at hacval
  unfold Game.resolve_damage_step_loop0
  apply loop.spec_decr_nat
    (fun x => g.combat.length - x.2.val)
    (fun x => x.2.val ≤ g.combat.length ∧
      abstract x.1 = record (abstract initial) (allEvents g x.2.val) ∧
      Bounded (abstract x.1) (405*x.2.val))
  · rintro ⟨ledger,i⟩ ⟨hi,hledger,hbound⟩
    dsimp only at hi hledger hbound
    unfold Game.resolve_damage_step_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len g.combat
    · have hidx : i.val < g.combat.val.length := by scalar_tac
      have hi40 : i.val < 40 := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c,hce⟩
      have hcm : c ∈ g.combat.val := by rw [hce]; exact List.getElem_mem _
      obtain ⟨hl,he,hface,hs⟩ := hentries c hcm
      step with CombatMenus.clone_combat c as ⟨copy,hcopy⟩
      subst copy
      step with CombatLookup.permanent_total g g.active c.attacker (h.boards _) (h.unique _) as ⟨found,hfound⟩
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
        have hfa := playerAmount_bound g c a ha hface
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) = some a from hf, bind_ok]
        rw [Keywords.characteristics_all_refines a.card ha]
        simp only [bind_ok, AdvancedParticipation.deals_damage g a ha]
        by_cases hea : AdvancedParticipation.eligible g a = true
        · simp only [hea, ↓reduceIte]
          rw [Mana.facts_all_refines a.card ha]
          simp only [bind_ok]
          step with AdvancedGrant.attacker_trample g a.card ha (h.cards g.active) as ⟨trample,htrample⟩
          simp only [htrample]
          step with player_damage g c a ha as ⟨damage,hdamage⟩
          have hdamax : damage.val ≤ 5 := by omega
          step with player_checked ledger active (Keywords.characteristics a.card.val) damage (405*i.val)
            hac hbound (by omega) as ⟨afterFace,hafterFace,hboundFace⟩
          simp +zeta +iota (config := { failIfUnchanged := false }) only [Prod.casesOn, bind_ok]
          have hblock := blockers g h c a ha hid hl he hs afterFace (405*i.val + damage.val) hboundFace (by omega)
          simp only [hea] at hblock
          step with hblock as ⟨afterCombat,hafterCombat,hboundCombat⟩
          step as ⟨next,hn⟩
          refine ⟨by scalar_tac, ?_, bounded_mono hboundCombat (by omega), by scalar_tac⟩
          simp [hn, allEvents_succ g i.val hidx, ← hce, combatEvents, hf, hea,
            hafterCombat, hafterFace, hledger, record, List.foldl_append, applyEvent,
            Keywords.characteristics, hacval, hdamage]
        · simp only [hea, Bool.false_eq_true, ↓reduceIte, bind_ok]
          have hblock := blockers g h c a ha hid hl he hs ledger (405*i.val) hbound (by omega)
          have hfalse : AdvancedParticipation.eligible g a = false := Bool.eq_false_iff.mpr hea
          simp only [hfalse] at hblock
          step with hblock as ⟨afterCombat,hafterCombat,hboundCombat⟩
          step as ⟨next,hn⟩
          refine ⟨by scalar_tac, ?_, bounded_mono hboundCombat (by omega), by scalar_tac⟩
          simp [hn, allEvents_succ g i.val hidx, ← hce, combatEvents, hf, hea,
            hafterCombat, hledger, record, List.foldl_append]
    · have hend : i.val = g.combat.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨by simpa [hend] using hledger, by simpa [hend] using hbound⟩
  · exact ⟨by simp, by simp [allEvents, record], by simpa using hinit⟩

end AdvancedAccumulate
