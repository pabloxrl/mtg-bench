import LegacyCharacteristics
import CombatInvariant
import CombatAllocation
import AdvancedPending

open Aeneas Aeneas.Std mtg_engine

namespace CombatPending
open Mana CombatAllocation CombatInvariant

def board (g : Game) := (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val

def attackPower (g : Game) (id : U8) : Nat :=
  (((board g).find? (fun p => p.id == id)).map (fun p => TwoDeck.combatPower (TwoDeck.permanent p))).getD 0

def Pending (g : Game) (c : Combat) : Prop :=
  c.blockers.val ≠ [] ∧ c.assigned_player.val + total c.assigned.val < attackPower g c.attacker ∧
    ∃ p ∈ board g, p.id = c.attacker ∧ AdvancedParticipation.eligible g p = true

instance (g : Game) (c : Combat) : Decidable (Pending g c) := inferInstanceAs (Decidable (_ ∧ _))

def Next (g : Game) (r : Option Usize) : Prop :=
  match r with
  | none => ∀ c ∈ g.combat.val, ¬Pending g c
  | some i => i.val < g.combat.val.length ∧
      ∃ c, g.combat.val[i.val]? = some c ∧ Pending g c ∧
        ∀ j < i.val, ∀ d, g.combat.val[j]? = some d → ¬Pending g d

theorem power_facts (c : cards.Card) (hc : c.val < 52) :
    (facts c).power.val = TwoDeck.power c.val ∧ TwoDeck.power c.val ≤ 5 := by
  have hf : ∀ i : Fin 52,
      (cards.CATALOG.val[i.val]!).power.val = TwoDeck.power i.val ∧ TwoDeck.power i.val ≤ 5 := by
    intro i; fin_cases i <;> decide +kernel
  exact hf ⟨c.val, hc⟩

theorem power_lookup {decks g} (h : Inv decks g) (p : Permanent) (hp : p ∈ board g) :
    attackPower g p.id = TwoDeck.combatPower (TwoDeck.permanent p) := by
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
    ∃ p ∈ board g, p.id = c.attacker ∧ p.card.val < 52 ∧
      c.assigned_player.val + total c.assigned.val ≤ TwoDeck.combatPower (TwoDeck.permanent p) := by
  have he := (CombatState.entries h.valid (TwoDeck.combat c) (List.mem_map.mpr ⟨c, hc, rfl⟩)).1
  obtain ⟨a, ha, hid, hland, ht, hs, hsum⟩ := he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have hcard := (h.valid.1 (TwoDeck.player g.active)).2.2.2.2.2.2
    (TwoDeck.permanent p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  refine ⟨p, hp, ?_, hcard.1, hsum⟩
  change p.id.val = c.attacker.val at hid
  scalar_tac

theorem assignment_bound {decks g} (h : Inv decks g) (c : Combat) (hc : c ∈ g.combat.val) :
    c.assigned.length ≤ 40 ∧ c.assigned_player.val + total c.assigned.val ≤ 23 := by
  have hcm : TwoDeck.combat c ∈ (TwoDeck.abstract g).combat := List.mem_map.mpr ⟨c, hc, rfl⟩
  have hb := CombatState.blockers_length h.valid (TwoDeck.combat c) hcm
  have hl := (CombatState.entries h.valid (TwoDeck.combat c) hcm).2.1
  have hboard := (h.valid.1 (TwoDeck.other (TwoDeck.player g.active))).2.2.2.2.2.1
  simp only [TwoDeck.abstract, TwoDeck.combat, TwoDeck.seat, List.length_map] at hb hl hboard
  obtain ⟨p, hp, _, hcard, hsum⟩ := attacker h c hc
  have temp := DeploymentInvariant.temporary_at h g.active p hp
  have base := (power_facts p.card hcard).2
  have plain := DeploymentInvariant.plain_at h g.active p hp
  have bound : TwoDeck.combatPower (TwoDeck.permanent p) ≤ 23 := by
    simp only [TwoDeck.combatPower,TwoDeck.permanent,SpellTemporaryBounds.Stats,plain.1,plain.2,Option.isSome_none,Bool.false_eq_true,ite_false,Int.natCast_zero,Int.add_zero] at *
    omega
  refine ⟨?_, le_trans hsum bound⟩
  change c.assigned.val.length ≤ 40
  omega

/-- Structural premises also cover the internal instant after the final point
    is assigned and before resolution switches the public phase to Main2. -/
structure Domain (g : Game) : Prop where
  combat_bound : g.combat.length ≤ 40
  board_bound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40
  active_cards : ∀ p ∈ board g, p.card.val < 52
  power_budget : ∀ p ∈ board g,
    PermanentPower.Bounds p
  unique : ∀ p ∈ board g, ∀ q ∈ board g, p.id = q.id → p = q
  attackers : ∀ c ∈ g.combat.val, ∃ p ∈ board g, p.id = c.attacker ∧ p.card.val < 52 ∧
    c.assigned_player.val + total c.assigned.val ≤ TwoDeck.combatPower (TwoDeck.permanent p)
  assignments : ∀ c ∈ g.combat.val, c.assigned.length ≤ 40 ∧ c.assigned_player.val + total c.assigned.val ≤ 23

theorem domain {decks g} (h : Inv decks g) : Domain g := by
  refine ⟨combat_bound h, ?_, ?_, ?_, ?_, attacker h, assignment_bound h⟩
  · simpa [TwoDeck.abstract, TwoDeck.seat] using (h.valid.1 (TwoDeck.player g.active)).2.2.2.2.2.1
  · intro p hp
    exact ((h.valid.1 (TwoDeck.player g.active)).2.2.2.2.2.2 (TwoDeck.permanent p)
      (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
  · intro p hp
    have hc := ((h.valid.1 (TwoDeck.player g.active)).2.2.2.2.2.2 (TwoDeck.permanent p)
      (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
    have temp := DeploymentInvariant.temporary_at h g.active p hp
    have base := power_facts p.card hc
    simp only [SpellTemporaryBounds.Stats] at temp
    have plain := DeploymentInvariant.plain_at h g.active p hp
    exact LegacyCharacteristics.power p plain.1 plain.2 (by omega) (by omega)
  · intro p hp q hq hid
    exact board_id_unique h g.active p q hp hq hid

theorem Domain.phase_actor {g} (h : Domain g) (phase : Phase) (actor : Player) :
    Domain {g with phase, actor} :=
  ⟨h.combat_bound, h.board_bound, h.active_cards, h.power_budget, h.unique, h.attackers, h.assignments⟩

theorem power_lookup_domain {g} (h : Domain g) (p : Permanent) (hp : p ∈ board g) :
    attackPower g p.id = TwoDeck.combatPower (TwoDeck.permanent p) := by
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

theorem pending_equiv {g} (h : Domain g) (c : Combat) :
    Pending g c ↔ AdvancedPending.pending g c = true := by
  unfold Pending AdvancedPending.pending
  change (_ ∧ _ ∧ _) ↔ ((board g).find? (fun p => p.id == c.attacker)).any _ = true
  cases hf : (board g).find? (fun p => p.id == c.attacker) with
  | none =>
    simp only [Option.any_none, Bool.false_eq_true, iff_false, not_and]
    rintro _ _ ⟨p,hp,hid,_⟩
    have he := List.find?_eq_none.mp hf p hp
    simp [hid] at he
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hid : p.id = c.attacker := by simpa using List.find?_some hf
    have hpower : attackPower g c.attacker = TwoDeck.combatPower (TwoDeck.permanent p) := by
      rw [← hid, power_lookup_domain h p hp]
    have correspondence := PermanentPower.abstract p (by have := h.active_cards p hp; omega)
    simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, hpower, correspondence]
    constructor
    · rintro ⟨hb,ha,q,hq,hqid,he⟩
      have eq := h.unique q hq p hp (hqid.trans hid.symm)
      subst q
      exact ⟨⟨he,hb⟩,ha⟩
    · rintro ⟨⟨he,hb⟩,ha⟩
      exact ⟨hb,ha,p,hp,hid,he⟩

theorem next_equiv {g} (h : Domain g) (r : Option Usize) :
    Next g r ↔ AdvancedPending.Next g r := by
  cases r <;> simp only [Next, AdvancedPending.Next, pending_equiv h, Bool.not_eq_true]

@[step] theorem pending_domain {g} (h : Domain g) :
    Game.pending_damage g ⦃ r => Next g r ⦄ := by
  apply WP.spec_mono (AdvancedPending.checked g h.combat_bound h.board_bound h.unique h.active_cards h.power_budget h.assignments)
  intro r hr
  exact (next_equiv h r).mpr hr

@[step] theorem pending_checked {decks g} (h : Inv decks g) :
    Game.pending_damage g ⦃ r => Next g r ⦄ := pending_domain (domain h)

theorem none_full {g} (h : Domain g) (hn : Next g none) (c : Combat)
    (hc : c ∈ g.combat.val) (hb : c.blockers.val ≠ [])
    (hel : ∃ p ∈ board g, p.id = c.attacker ∧ AdvancedParticipation.eligible g p = true) :
    c.assigned_player.val + total c.assigned.val = attackPower g c.attacker := by
  have hnot := hn c hc
  obtain ⟨p, hp, hid, hcard, hsum⟩ := h.attackers c hc
  have he : attackPower g c.attacker = TwoDeck.combatPower (TwoDeck.permanent p) := by rw [← hid, power_lookup_domain h p hp]
  have hge : attackPower g c.attacker ≤ c.assigned_player.val + total c.assigned.val := by
    by_contra hn
    exact hnot ⟨hb,by omega,hel⟩
  rw [he] at *
  omega

end CombatPending
