import AdvancedResolve
import AdvancedBudget

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedPreservation
open AdvancedResolve AdvancedLedger AdvancedAccumulate AdvancedEvents AdvancedSurvivors

theorem marked_origin {s r : Seat} {damage : Array U16 80#usize} (h : Marked s r damage)
    (p : Permanent) (hp : p ∈ r.board.val) :
    ∃ q ∈ s.board.val, TwoDeck.permanent p = CombatMark.marked damage q := by
  have hm : TwoDeck.permanent p ∈ s.board.val.map (CombatMark.marked damage) := by
    rw [← h.board]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  exact ⟨q,hq,he.symm⟩

theorem marked_unique {s r : Seat} {damage : Array U16 80#usize} (h : Marked s r damage)
    (hu : ∀ a ∈ s.board.val, ∀ b ∈ s.board.val, a.id = b.id → a = b) :
    ∀ a ∈ r.board.val, ∀ b ∈ r.board.val, a.id = b.id → a = b := by
  intro a ha b hb hid
  obtain ⟨x,hx,hexa⟩ := marked_origin h a ha
  obtain ⟨y,hy,heyb⟩ := marked_origin h b hb
  have hax := congrArg TwoDeck.Permanent.id hexa
  have hby := congrArg TwoDeck.Permanent.id heyb
  change a.id.val = x.id.val at hax
  change b.id.val = y.id.val at hby
  have hxy : x.id = y.id := by scalar_tac
  have he := hu x hx y hy hxy
  apply CombatMark.permanent_injective
  rw [hexa, heyb, he]

theorem marked_length {s r : Seat} {damage : Array U16 80#usize} (h : Marked s r damage) :
    r.board.length = s.board.length := by
  have he := congrArg List.length h.board
  simpa using he

theorem killed_origin {s r : Seat} {dt : Array Bool 80#usize} (h : Killed s r dt)
    (p : Permanent) (hp : p ∈ r.board.val) : p ∈ s.board.val := by
  rw [h.board] at hp
  exact ((AdvancedDeaths.survivor_origin dt s.board.val p).mp hp).1

theorem killed_unique {s r : Seat} {dt : Array Bool 80#usize} (h : Killed s r dt)
    (hu : ∀ a ∈ s.board.val, ∀ b ∈ s.board.val, a.id = b.id → a = b) :
    ∀ a ∈ r.board.val, ∀ b ∈ r.board.val, a.id = b.id → a = b := by
  intro a ha b hb hid
  exact hu a (killed_origin h a ha) b (killed_origin h b hb) hid

theorem killed_capacity {s r : Seat} {dt : Array Bool 80#usize} (h : Killed s r dt) :
    r.graveyard.length + r.board.length = s.graveyard.length + s.board.length := by
  have he := (AdvancedDeaths.partition dt s.board.val).length_eq
  simp only [List.length_append, List.length_map] at he
  change r.graveyard.val.length + r.board.val.length = s.graveyard.val.length + s.board.val.length
  rw [h.graveyard, h.board, List.length_append]
  omega

theorem killed_marked_bound {s r : Seat} {dt : Array Bool 80#usize} (h : Killed s r dt)
    (hc : ∀ p ∈ s.board.val, p.card.val < 32)
    (hland : ∀ p ∈ s.board.val, (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19) → p.damage.val ≤ 240) :
    ∀ p ∈ r.board.val, p.damage.val ≤ 240 := by
  intro p hp
  have hm := killed_origin h p hp
  have hsurv := hp
  rw [h.board] at hsurv
  have hnot := (List.mem_filter.mp hsurv).2
  simp only [AdvancedDeaths.dead, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnot
  rcases hnot with hl | ⟨hd,_⟩
  · apply hland p hm
    simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using hl
  · have hb : (Mana.facts p.card).toughness.val ≤ 6 := by
      have all : ∀ i : Fin 32, (cards.CATALOG.val[i.val]!).toughness.val ≤ 6 := by
        intro i; fin_cases i <;> decide +kernel
      exact all ⟨p.card.val, hc p hm⟩
    omega

theorem effect_gain_bound {g r : Game} (heffect : Effect g r) (h : AdvancedAccumulate.Domain g)
    (hc : g.combat.length ≤ 40) (hb : AdvancedBudget.blockersCount g g.combat.length ≤ 40)
    (ha : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 5) :
    ∀ p, (seatAt r p).life.val ≤ (seatAt g p).life.val + 200 := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := heffect
  have hgain : ∀ p, (ledger.gain.val[index p]!).val ≤ 200 := by
    intro p
    have hb := AdvancedBudget.gain_bound g h hc hb ha p
    rw [← hledger] at hb
    have hi : index p < ledger.gain.val.length := by cases p <;> simp [index]
    simpa [abstract, List.getElem?_eq_getElem hi] using hb
  intro p
  rw [hr]
  cases hg : g.active <;> cases p <;>
    simp [seatAt, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.getElem_set,
      idx, hurtSeats, credited, hg, Foundation.other, ho0.life, ho1.life, hm0.life, hm1.life] at * <;>
    have h0 := hgain .One <;> have h1 := hgain .Two <;>
    simp [index, seatAt, TwoDeck.atPlayer, TwoDeck.player] at h0 h1 hal hdl ⊢ <;> omega

end AdvancedPreservation
