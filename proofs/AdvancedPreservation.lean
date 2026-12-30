import AdvancedResolve
import AdvancedBudget

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedPreservation
open AdvancedResolve AdvancedLedger AdvancedAccumulate AdvancedEvents AdvancedSurvivors

theorem marked_origin {s r : Seat} {damage : Array U16 240#usize} (h : Marked s r damage)
    (p : Permanent) (hp : p ∈ r.board.val) :
    ∃ q ∈ s.board.val, TwoDeck.permanent p = CombatMark.marked damage q := by
  have hm : TwoDeck.permanent p ∈ s.board.val.map (CombatMark.marked damage) := by
    rw [← h.board]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  exact ⟨q,hq,he.symm⟩

theorem marked_unique {s r : Seat} {damage : Array U16 240#usize} (h : Marked s r damage)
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

theorem marked_length {s r : Seat} {damage : Array U16 240#usize} (h : Marked s r damage) :
    r.board.length = s.board.length := by
  have he := congrArg List.length h.board
  simpa using he

theorem killed_origin {s r : Seat} {dt : Array Bool 240#usize} (h : Killed s r dt)
    (p : Permanent) (hp : p ∈ r.board.val) : p ∈ s.board.val := by
  rw [h.board] at hp
  exact ((AdvancedDeaths.survivor_origin dt s.board.val p).mp hp).1

theorem killed_unique {s r : Seat} {dt : Array Bool 240#usize} (h : Killed s r dt)
    (hu : ∀ a ∈ s.board.val, ∀ b ∈ s.board.val, a.id = b.id → a = b) :
    ∀ a ∈ r.board.val, ∀ b ∈ r.board.val, a.id = b.id → a = b := by
  intro a ha b hb hid
  exact hu a (killed_origin h a ha) b (killed_origin h b hb) hid

theorem killed_capacity {s r : Seat} {dt : Array Bool 240#usize} (h : Killed s r dt) :
    r.graveyard.length + r.board.length = s.graveyard.length + s.board.length := by
  have he := (AdvancedDeaths.partition_physical dt s.board.val (fun p hp => (h.plain p hp).1)).length_eq
  simp only [List.length_append, List.length_map] at he
  change r.graveyard.val.length + r.board.val.length = s.graveyard.val.length + s.board.val.length
  rw [h.graveyard, h.board, List.length_append]
  omega

theorem killed_marked_bound {s r : Seat} {dt : Array Bool 240#usize} (h : Killed s r dt)
    (ht : ∀ p ∈ s.board.val,
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 241)
    (hland : ∀ p ∈ s.board.val, (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37) → p.damage.val ≤ 240) :
    ∀ p ∈ r.board.val, p.damage.val ≤ 240 := by
  intro p hp
  have hm := killed_origin h p hp
  have hsurv := hp
  rw [h.board] at hsurv
  have hnot := (List.mem_filter.mp hsurv).2
  have plain := h.plain p hm
  simp only [AdvancedDeaths.dead, PermanentToughness.effective, PermanentToughness.printed, plain.1, plain.2, Option.isSome_none, Bool.false_eq_true, ite_false, Int.natCast_zero, Int.add_zero, Option.isNone_none, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnot
  rcases hnot with hl | ⟨hd,_⟩
  · apply hland p hm
    simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using hl
  · have hb := ht p hm
    omega

set_option maxRecDepth 2048 in
theorem effect_gain_bound {g r : Game} (heffect : Effect g r) (h : AdvancedResolve.Domain g) :
    ∀ p, (seatAt r p).life.val ≤ (seatAt g p).life.val + 200 := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := heffect
  have hgain : ∀ p, (ledger.gain.val[index p]!).val ≤ 200 := by
    intro p
    have hb := AdvancedBudget.gain_bound g h.attackers h.blockers h.powers h.assignedPower p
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

def SeatSafe (s : Seat) : Prop :=
  s.board.length ≤ 40 ∧
  (∀ a ∈ s.board.val, ∀ b ∈ s.board.val, a.id = b.id → a = b) ∧
  (∀ p ∈ s.board.val, p.card.val < 52) ∧
  (∀ p ∈ s.board.val, p.id.val < 80)

theorem marked_safe {s r : Seat} {damage : Array U16 240#usize}
    (h : Marked s r damage) (hs : SeatSafe s) : SeatSafe r :=
  ⟨h.bound hs.1, marked_unique h hs.2.1, h.cards hs.2.2.1, h.ids hs.2.2.2⟩

theorem killed_safe {s r : Seat} {dt : Array Bool 240#usize}
    (h : Killed s r dt) (hs : SeatSafe s) : SeatSafe r := by
  refine ⟨?_, killed_unique h hs.2.1, ?_, ?_⟩
  · change r.board.val.length ≤ 40
    rw [h.board]
    exact Nat.le_trans (AdvancedDeaths.survivors_length dt s.board.val) hs.1
  · intro p hp; exact hs.2.2.1 p (killed_origin h p hp)
  · intro p hp; exact hs.2.2.2 p (killed_origin h p hp)

theorem marked_power {s r : Seat} {damage : Array U16 240#usize}
    (h : Marked s r damage)
    (hs : ∀ p ∈ s.board.val,
      -32768 ≤ ((Mana.facts p.card).power.val : Int) + p.temporary.power.val ∧
      ((Mana.facts p.card).power.val : Int) + p.temporary.power.val ≤ 23) :
    ∀ p ∈ r.board.val,
      -32768 ≤ ((Mana.facts p.card).power.val : Int) + p.temporary.power.val ∧
      ((Mana.facts p.card).power.val : Int) + p.temporary.power.val ≤ 23 := by
  intro p hp
  obtain ⟨q,hq,he⟩ := marked_origin h p hp
  have hec := congrArg TwoDeck.Permanent.card he
  have het := congrArg TwoDeck.Permanent.temporaryPower he
  change p.card.val = q.card.val at hec
  change p.temporary.power.val = q.temporary.power.val at het
  have hcard : p.card = q.card := UScalar.eq_of_val_eq hec
  simpa [hcard, het] using hs q hq

theorem marked_plain {s r : Seat} {damage : Array U16 240#usize}
    (h : Marked s r damage)
    (plain : ∀ p ∈ s.board.val, p.token = none ∧ p.plus_one_counters.val = 0) :
    ∀ p ∈ r.board.val, p.token = none ∧ p.plus_one_counters.val = 0 := by
  intro p hp
  obtain ⟨q,hq,he⟩ := marked_origin h p hp
  have token := congrArg TwoDeck.Permanent.token he
  have counters := congrArg TwoDeck.Permanent.plusOneCounters he
  change p.token = q.token at token
  change p.plus_one_counters.val = q.plus_one_counters.val at counters
  rw [token,counters]
  exact plain q hq

theorem effect_basic_domain {g r : Game} (heffect : Effect g r) (h : AdvancedAccumulate.Domain g) :
    AdvancedAccumulate.Domain r := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := heffect
  have hs : ∀ p, SeatSafe (TwoDeck.atPlayer (hurtSeats g al dl) (TwoDeck.player p)) := by
    intro p
    have hb := (hurt_properties g al dl p).1
    exact ⟨by rw [hb]; exact h.boards p,
      by rw [hb]; exact h.unique p,
      by rw [hb]; exact h.cards p,
      by rw [hb]; exact h.ids p⟩
  have hs0 := killed_safe ho0 (marked_safe hm0 (hs .One))
  have hs1 := killed_safe ho1 (marked_safe hm1 (hs .Two))
  have hrboard : ∀ p, board r p = (match p with | .One => o0 | .Two => o1).board := by
    intro p
    cases p <;> simp [hr, board, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.getElem_set]
  have hp0 := marked_power hm0 (by
    have hb := (hurt_properties g al dl .One).1
    simp only [TwoDeck.player] at hb
    rw [hb]
    exact h.powerBudget .One)
  have hp1 := marked_power hm1 (by
    have hb := (hurt_properties g al dl .Two).1
    simp only [TwoDeck.player] at hb
    rw [hb]
    exact h.powerBudget .Two)
  have plain0 := marked_plain hm0 (by
    intro p hp
    have hb := (hurt_properties g al dl .One).1
    simp only [TwoDeck.player] at hb
    rw [hb] at hp
    exact ⟨h.physical .One p hp,h.counters .One p hp⟩)
  have plain1 := marked_plain hm1 (by
    intro p hp
    have hb := (hurt_properties g al dl .Two).1
    simp only [TwoDeck.player] at hb
    rw [hb] at hp
    exact ⟨h.physical .Two p hp,h.counters .Two p hp⟩)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro p; rw [hrboard]; cases p
    · exact hs0.1
    · exact hs1.1
  · intro p; rw [hrboard]; cases p
    · exact hs0.2.1
    · exact hs1.2.1
  · intro p; rw [hrboard]; cases p
    · exact hs0.2.2.1
    · exact hs1.2.2.1
  · intro player p hp
    rw [hrboard] at hp
    cases player with
    | One => exact hp0 p (killed_origin ho0 p hp)
    | Two => exact hp1 p (killed_origin ho1 p hp)
  · intro p; rw [hrboard]; cases p
    · exact hs0.2.2.2
    · exact hs1.2.2.2
  · intro player p hp
    rw [hrboard] at hp
    cases player with
    | One => exact (plain0 p (killed_origin ho0 p hp)).1
    | Two => exact (plain1 p (killed_origin ho1 p hp)).1
  · intro player p hp
    rw [hrboard] at hp
    cases player with
    | One => exact (plain0 p (killed_origin ho0 p hp)).2
    | Two => exact (plain1 p (killed_origin ho1 p hp)).2

set_option maxHeartbeats 800000 in
/-- Combat marking and removal preserve immutable identity and temporary toughness. -/
theorem effect_toughness {g r : Game} (heffect : Effect g r)
    (P : cards.Card → Int → Prop)
    (h : ∀ player, ∀ p ∈ (board g player).val, P p.card p.temporary.toughness.val) :
    ∀ player, ∀ p ∈ (board r player).val, P p.card p.temporary.toughness.val := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := heffect
  have transfer {s m o : Seat} (hm : Marked s m ledger.damage) (ho : Killed m o ledger.deathtouch)
      (hs : ∀ p ∈ s.board.val, P p.card p.temporary.toughness.val) :
      ∀ p ∈ o.board.val, P p.card p.temporary.toughness.val := by
    intro p hp
    obtain ⟨q,hq,he⟩ := marked_origin hm p (killed_origin ho p hp)
    have hec := congrArg TwoDeck.Permanent.card he
    have het := congrArg TwoDeck.Permanent.temporaryToughness he
    change p.card.val = q.card.val at hec
    change p.temporary.toughness.val = q.temporary.toughness.val at het
    have hcard : p.card = q.card := UScalar.eq_of_val_eq hec
    simpa [hcard, het] using hs q hq
  have hs : ∀ player, ∀ p ∈ (TwoDeck.atPlayer (hurtSeats g al dl) (TwoDeck.player player)).board.val,
      P p.card p.temporary.toughness.val := by
    intro player
    rw [(hurt_properties g al dl player).1]
    exact h player
  have hrboard : ∀ player, board r player = (match player with | .One => o0 | .Two => o1).board := by
    intro player
    cases player <;> simp [hr, board, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.getElem_set]
  have hp0 := transfer hm0 ho0 (hs .One)
  have hp1 := transfer hm1 ho1 (hs .Two)
  intro player
  rw [hrboard]
  cases player with
  | One => exact hp0
  | Two => exact hp1

theorem retained_bounds (g r : Game)
    (hr : r = {g with combat := r.combat})
    (he : r.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries g g.combat.val)
    {bound : Nat} (hc : g.combat.length ≤ bound) (hb : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    r.combat.length ≤ bound ∧
    (∀ c ∈ r.combat.val, c.blockers.length ≤ 40 ∧ c.assigned.length = c.blockers.length ∧
      c.assigned_player.val = 0 ∧ CombatAllocation.total c.assigned.val = 0) := by
  constructor
  · have hl := congrArg List.length he
    simp only [List.length_map, AdvancedSurvivors.entries] at hl
    have hbnd := List.length_filter_le (fun c => live g g.active c.attacker) g.combat.val
    change r.combat.val.length ≤ bound
    change g.combat.val.length ≤ bound at hc
    omega
  · intro c hcm
    have hm : TwoDeck.combat c ∈ AdvancedSurvivors.entries g g.combat.val := by
      rw [← he]; exact List.mem_map.mpr ⟨c,hcm,rfl⟩
    simp only [AdvancedSurvivors.entries, List.mem_map, List.mem_filter] at hm
    obtain ⟨old,⟨hold,_⟩,heq⟩ := hm
    have hbl := congrArg (fun c : TwoDeck.Combat => c.blockers.length) heq
    have hal := congrArg (fun c : TwoDeck.Combat => c.assigned.length) heq
    have hap := congrArg TwoDeck.Combat.assignedPlayer heq
    have has := congrArg (fun c : TwoDeck.Combat => c.assigned.sum) heq
    simp only [AdvancedSurvivors.entry, TwoDeck.combat, List.length_map, List.length_replicate,
      List.sum_replicate, Nat.mul_zero] at hbl hal hap has
    have hfilter := List.length_filter_le (live g (Foundation.other g.active)) old.blockers.val
    have h40 : old.blockers.val.length ≤ 40 := hb old hold
    change c.blockers.val.length ≤ 40 ∧ c.assigned.val.length = c.blockers.val.length ∧ _
    exact ⟨by simpa [AdvancedSurvivors.Blockers] using (hbl ▸ Nat.le_trans hfilter h40),
      by omega, hap.symm, by simpa [CombatAllocation.total] using has.symm⟩

theorem marked_capacity {s r : Seat} {damage : Array U16 240#usize} (h : Marked s r damage) :
    r.graveyard.length + r.board.length = s.graveyard.length + s.board.length := by
  rw [h.graveyard, marked_length h]

theorem effect_capacity {g r : Game} (heffect : Effect g r) :
    ∀ p, (seatAt r p).graveyard.length + (seatAt r p).board.length =
      (seatAt g p).graveyard.length + (seatAt g p).board.length := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := heffect
  have h0 := (killed_capacity ho0).trans (marked_capacity hm0)
  have h1 := (killed_capacity ho1).trans (marked_capacity hm1)
  have hp0 := hurt_properties g al dl .One
  have hp1 := hurt_properties g al dl .Two
  dsimp only [TwoDeck.player] at hp0 hp1
  rw [hp0.1, hp0.2] at h0
  rw [hp1.1, hp1.2] at h1
  intro p
  cases p <;> simp only [hr, seatAt, TwoDeck.player, TwoDeck.atPlayer, Array.set_val_eq, List.getElem_set]
  · simpa [seatAt, TwoDeck.atPlayer, TwoDeck.player] using h0
  · simpa [seatAt, TwoDeck.atPlayer, TwoDeck.player] using h1

end AdvancedPreservation
