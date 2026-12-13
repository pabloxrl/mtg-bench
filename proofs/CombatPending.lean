import CombatInvariant
import CombatAllocation

open Aeneas Aeneas.Std mtg_engine

namespace CombatPending
open Mana CombatAllocation CombatInvariant

def board (g : Game) := (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val

def attackPower (g : Game) (id : U8) : Nat :=
  (((board g).find? (fun p => p.id == id)).map (fun p => TwoDeck.power p.card.val)).getD 0

def Pending (g : Game) (c : Combat) : Prop :=
  c.blockers.val ≠ [] ∧ total c.assigned.val < attackPower g c.attacker

instance (g : Game) (c : Combat) : Decidable (Pending g c) := inferInstanceAs (Decidable (_ ∧ _))

def Next (g : Game) (r : Option Usize) : Prop :=
  match r with
  | none => ∀ c ∈ g.combat.val, ¬Pending g c
  | some i => i.val < g.combat.val.length ∧
      ∃ c, g.combat.val[i.val]? = some c ∧ Pending g c ∧
        ∀ j < i.val, ∀ d, g.combat.val[j]? = some d → ¬Pending g d

theorem power_facts (c : cards.Card) (hc : c.val < 14) :
    (facts c).power.val = TwoDeck.power c.val ∧ TwoDeck.power c.val ≤ 5 := by
  have hf : ∀ i : Fin 14,
      (cards.CATALOG.val[i.val]!).power.val = TwoDeck.power i.val ∧ TwoDeck.power i.val ≤ 5 := by
    intro i; fin_cases i <;> decide +kernel
  exact hf ⟨c.val, hc⟩

theorem power_lookup {decks g} (h : Inv decks g) (p : Permanent) (hp : p ∈ board g) :
    attackPower g p.id = TwoDeck.power p.card.val := by
  unfold attackPower
  cases hf : (board g).find? (fun q => q.id == p.id) with
  | none =>
    have he := List.find?_eq_none.mp hf p hp
    simp at he
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hi : q.id = p.id := by simpa using List.find?_some hf
    have he := board_id_unique h g.active q p hq hp hi
    simp [he]

theorem attacker {decks g} (h : Inv decks g) (c : Combat) (hc : c ∈ g.combat.val) :
    ∃ p ∈ board g, p.id = c.attacker ∧ p.card.val < 14 ∧
      total c.assigned.val ≤ TwoDeck.power p.card.val := by
  have he := (CombatState.entries h.valid (TwoDeck.combat c) (List.mem_map.mpr ⟨c, hc, rfl⟩)).1
  obtain ⟨a, ha, hid, hland, ht, hs, hsum⟩ := he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have hcard := (h.valid.1 (TwoDeck.player g.active)).2.2.2.2.2.2
    (TwoDeck.permanent p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  refine ⟨p, hp, ?_, hcard.1, hsum⟩
  change p.id.val = c.attacker.val at hid
  scalar_tac

theorem assignment_bound {decks g} (h : Inv decks g) (c : Combat) (hc : c ∈ g.combat.val) :
    c.assigned.length ≤ 40 ∧ total c.assigned.val ≤ 5 := by
  have hcm : TwoDeck.combat c ∈ (TwoDeck.abstract g).combat := List.mem_map.mpr ⟨c, hc, rfl⟩
  have hb := CombatState.blockers_length h.valid (TwoDeck.combat c) hcm
  have hl := (CombatState.entries h.valid (TwoDeck.combat c) hcm).2.1
  have hboard := (h.valid.1 (TwoDeck.other (TwoDeck.player g.active))).2.2.2.2.2.1
  simp only [TwoDeck.abstract, TwoDeck.combat, TwoDeck.seat, List.length_map] at hb hl hboard
  obtain ⟨p, _, _, hcard, hsum⟩ := attacker h c hc
  refine ⟨?_, le_trans hsum (power_facts p.card hcard).2⟩
  change c.assigned.val.length ≤ 40
  omega

/-- Structural premises also cover the internal instant after the final point
    is assigned and before resolution switches the public phase to Main2. -/
structure Domain (g : Game) : Prop where
  combat_bound : g.combat.length ≤ 40
  board_bound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40
  unique : ∀ p ∈ board g, ∀ q ∈ board g, p.id = q.id → p = q
  attackers : ∀ c ∈ g.combat.val, ∃ p ∈ board g, p.id = c.attacker ∧ p.card.val < 14 ∧
    total c.assigned.val ≤ TwoDeck.power p.card.val
  assignments : ∀ c ∈ g.combat.val, c.assigned.length ≤ 40 ∧ total c.assigned.val ≤ 5

theorem domain {decks g} (h : Inv decks g) : Domain g := by
  refine ⟨combat_bound h, ?_, ?_, attacker h, assignment_bound h⟩
  · simpa [TwoDeck.abstract, TwoDeck.seat] using (h.valid.1 (TwoDeck.player g.active)).2.2.2.2.2.1
  · intro p hp q hq hid
    exact board_id_unique h g.active p q hp hq hid

theorem Domain.phase_actor {g} (h : Domain g) (phase : Phase) (actor : Player) :
    Domain {g with phase, actor} :=
  ⟨h.combat_bound, h.board_bound, h.unique, h.attackers, h.assignments⟩

theorem power_lookup_domain {g} (h : Domain g) (p : Permanent) (hp : p ∈ board g) :
    attackPower g p.id = TwoDeck.power p.card.val := by
  unfold attackPower
  cases hf : (board g).find? (fun q => q.id == p.id) with
  | none =>
    have he := List.find?_eq_none.mp hf p hp
    simp at he
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hi : q.id = p.id := by simpa using List.find?_some hf
    have he := h.unique q hq p hp hi
    simp [he]

@[step] theorem pending_domain {g} (h : Domain g) :
    Game.pending_damage g ⦃ r => Next g r ⦄ := by
  have hcb := h.combat_bound
  unfold Game.pending_damage Game.pending_damage_loop0
  apply loop.spec_decr_nat
    (fun i => g.combat.length - i.val)
    (fun i => i.val ≤ g.combat.length ∧
      ∀ j < i.val, ∀ c, g.combat.val[j]? = some c → ¬Pending g c)
  · intro i ⟨hi, hprior⟩
    unfold Game.pending_damage_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len g.combat
    · have hidx : i.val < g.combat.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c, hc⟩
      have hcm : c ∈ g.combat.val := by rw [hc]; exact List.getElem_mem _
      step with CombatMenus.clone_combat as ⟨c1, hc1⟩
      subst c1
      have hb := h.assignments c hcm
      step with assigned_sum c hb.1 hb.2 as ⟨id, blockers, assigned, hid, hblockers, hsum⟩
      subst id; subst blockers
      simp only [alloc.vec.Vec.is_empty, bind_ok]
      by_cases hempty : c.blockers.val = []
      · have hnp : ¬Pending g c := by simp [Pending, hempty]
        have hzero : c.blockers.length = 0 := by change c.blockers.val.length = 0; simp [hempty]
        simp only [hzero, decide_true, ↓reduceIte]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj d hd
        by_cases heq : j = i.val
        · subst j
          have hd_eq : d = c := by simpa [List.getElem?_eq_getElem hidx, hc] using hd.symm
          simpa [hd_eq] using hnp
        · exact hprior j (by scalar_tac) d hd
      · have hne : c.blockers.length ≠ 0 := by change c.blockers.val.length ≠ 0; simpa using hempty
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨p, hp, hpid, hcard, hps⟩ := h.attackers c hcm
        have hboard := h.board_bound
        rw [← hpid]
        step with CombatLookup.permanent g g.active p hboard
          hp (fun q hq hqid => h.unique q hq p hp hqid) as ⟨o, ho⟩
        simp only [ho, core.option.Option.unwrap, Result.ofOption, bind_ok]
        rw [facts_refines p.card hcard]
        simp only [bind_ok]
        have hpower : attackPower g c.attacker = (facts p.card).power.val := by
          rw [← hpid, power_lookup_domain h p hp, (power_facts p.card hcard).1]
        by_cases hmore : assigned < (facts p.card).power
        · simp only [hmore, ↓reduceIte, WP.spec_ok]
          refine ⟨hidx, c, by simp [hidx, hc], ?_, hprior⟩
          exact ⟨hempty, by rw [hpower, ← hsum]; scalar_tac⟩
        · simp only [hmore, ↓reduceIte]
          have hnp : ¬Pending g c := by
            intro hh
            have := hh.2
            rw [hpower, ← hsum] at this
            scalar_tac
          step
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro j hj d hd
          by_cases heq : j = i.val
          · subst j
            have hd_eq : d = c := by simpa [List.getElem?_eq_getElem hidx, hc] using hd.symm
            simpa [hd_eq] using hnp
          · exact hprior j (by scalar_tac) d hd
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = g.combat.val.length := by scalar_tac
      intro c hc
      obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc
      exact hprior j (by omega) c (by simp [hj, hjc])
  · simp

@[step] theorem pending_checked {decks g} (h : Inv decks g) :
    Game.pending_damage g ⦃ r => Next g r ⦄ := pending_domain (domain h)

theorem none_full {g} (h : Domain g) (hn : Next g none) (c : Combat)
    (hc : c ∈ g.combat.val) (hb : c.blockers.val ≠ []) :
    total c.assigned.val = attackPower g c.attacker := by
  have hnot := hn c hc
  obtain ⟨p, hp, hid, hcard, hsum⟩ := h.attackers c hc
  have he : attackPower g c.attacker = TwoDeck.power p.card.val := by rw [← hid, power_lookup_domain h p hp]
  simp only [Pending, not_and, not_lt] at hnot
  have hge := hnot hb
  rw [he] at *
  omega

end CombatPending
