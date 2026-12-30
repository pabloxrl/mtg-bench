import LegacyCharacteristics
import AdvancedAccumulate
import AdvancedStateBased
import AdvancedBudget
import TriggerLegacyDeaths

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedResolve
open CombatMark AdvancedEvents AdvancedLedger AdvancedAccumulate AdvancedSurvivors

def seatAt (g : Game) (p : Player) := TwoDeck.atPlayer g.seats (TwoDeck.player p)
abbrev idx (p : Player) : Usize := match p with | .One => 0#usize | .Two => 1#usize

theorem idx_bound (p : Player) : (idx p).val < 2 := by cases p <;> decide

theorem index_exact (p : Player) : Player.index p = .ok (idx p) := Foundation.player_index_refines p

structure Marked (initial after : Seat) (damage : Array U16 240#usize) : Prop where
  life : after.life = initial.life
  hand : after.hand = initial.hand
  library : after.library = initial.library
  graveyard : after.graveyard = initial.graveyard
  board : after.board.val.map TwoDeck.permanent = initial.board.val.map (marked damage)

theorem Marked.bound {initial after damage} (h : Marked initial after damage)
    (hb : initial.board.length ≤ 40) : after.board.length ≤ 40 := by
  have he := congrArg List.length h.board
  simp only [List.length_map] at he
  change after.board.val.length ≤ 40
  change initial.board.val.length ≤ 40 at hb
  omega

theorem Marked.cards {initial after damage} (h : Marked initial after damage)
    (hc : ∀ p ∈ initial.board.val, p.card.val < 52) :
    ∀ p ∈ after.board.val, p.card.val < 52 := by
  intro p hp
  have hm : TwoDeck.permanent p ∈ initial.board.val.map (marked damage) := by
    rw [← h.board]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  have hec := congrArg TwoDeck.Permanent.card he
  change q.card.val = p.card.val at hec
  rw [← hec]; exact hc q hq

/-- The legacy combat composition retains its initialized physical-card and
zero-counter boundary. Expanded effects use the shared removal composition. -/
theorem Marked.plain {s r : Seat} {damage : Array U16 240#usize}
    (h : Marked s r damage)
    (plain : ∀ p ∈ s.board.val, p.token = none ∧ p.plus_one_counters.val = 0) :
    ∀ p ∈ r.board.val, p.token = none ∧ p.plus_one_counters.val = 0 := by
  intro p hp
  have hm : TwoDeck.permanent p ∈ s.board.val.map (marked damage) := by
    rw [← h.board]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  have token := congrArg TwoDeck.Permanent.token he
  have counters := congrArg TwoDeck.Permanent.plusOneCounters he
  change q.token = p.token at token
  change q.plus_one_counters.val = p.plus_one_counters.val at counters
  rw [← token,← counters]
  exact plain q hq

/-- Ordered zone effect after all creatures have been marked from the same ledger. -/
structure Killed (initial after : Seat) (dt : Array Bool 240#usize) : Prop where
  life : after.life = initial.life
  hand : after.hand = initial.hand
  library : after.library = initial.library
  graveyard : after.graveyard.val = initial.graveyard.val ++ AdvancedDeaths.deaths dt initial.board.val
  board : after.board.val = AdvancedDeaths.survivors dt initial.board.val
  plain : ∀ p ∈ initial.board.val, p.token = none ∧ p.plus_one_counters.val = 0


theorem Marked.ids {initial after damage} (h : Marked initial after damage)
    (hi : ∀ p ∈ initial.board.val, p.id.val < 80) :
    ∀ p ∈ after.board.val, p.id.val < 80 := by
  intro p hp
  have hm : TwoDeck.permanent p ∈ initial.board.val.map (marked damage) := by
    rw [← h.board]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  have hei := congrArg TwoDeck.Permanent.id he
  change q.id.val = p.id.val at hei
  rw [← hei]; exact hi q hq

theorem Marked.toughness {initial after damage} (h : Marked initial after damage)
    (ht : ∀ p ∈ initial.board.val, PermanentToughness.Bounds p) :
    ∀ p ∈ after.board.val, PermanentToughness.Bounds p := by
  intro p hp
  have hm : TwoDeck.permanent p ∈ initial.board.val.map (marked damage) := by
    rw [← h.board]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  have hec := congrArg TwoDeck.Permanent.card he
  have het := congrArg TwoDeck.Permanent.temporaryToughness he
  have token := congrArg TwoDeck.Permanent.token he
  have counter := congrArg TwoDeck.Permanent.plusOneCounters he
  change q.card.val = p.card.val at hec
  change q.temporary.toughness.val = p.temporary.toughness.val at het
  change q.token = p.token at token
  change q.plus_one_counters.val = p.plus_one_counters.val at counter
  have hcard : q.card = p.card := UScalar.eq_of_val_eq hec
  have base : PermanentToughness.printed q = PermanentToughness.printed p := by
    simp [PermanentToughness.printed,hcard,token]
  exact ⟨by simpa only [base] using (ht q hq).base,
    by simpa only [counter] using (ht q hq).counters,
    by simpa only [base,het] using (ht q hq).temporary,
    by simpa only [PermanentToughness.effective,base,het,counter] using (ht q hq).total⟩

structure Domain (g : Game) extends AdvancedAccumulate.Domain g : Prop where
  toughnessBudget : ∀ seat, ∀ p ∈ (seatAt g seat).board.val, (Mana.facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767
  graves : ∀ p, (seatAt g p).graveyard.length ≤ 40
  life : ∀ p, (seatAt g p).life.val ≤ 40000
  marked_bound : ∀ p, ∀ q ∈ (seatAt g p).board.val, q.damage.val ≤ 240
  combat_bound : g.combat.length ≤ 24
  entries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40 ∧
      c.assigned.length = c.blockers.length ∧ c.assigned_player.val ≤ 23 ∧
      ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 23
  attackers : (g.combat.val.map Combat.attacker).Nodup
  blockers : (AdvancedBudget.blockerIds g g.combat.length).Nodup
  powers : ∀ player, ((board g player).val.map AdvancedBudget.effectivePower).sum ≤ 200
  assignedPower : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
    c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ AdvancedBudget.potential g g.active c.attacker

def credited (g : Game) (activeLife : U16) : Array Seat 2#usize :=
  g.seats.set (idx g.active) {seatAt g g.active with life := activeLife}

def hurtSeats (g : Game) (activeLife defenderLife : U16) : Array Seat 2#usize :=
  (credited g activeLife).set (idx (Foundation.other g.active))
    {seatAt g (Foundation.other g.active) with life := defenderLife}

def Effect (g r : Game) : Prop :=
  ∃ (ledger : DamageLedger) (activeLife defenderLife : U16) (m0 m1 out0 out1 : Seat),
    abstract ledger = record ⟨List.replicate 240 0, List.replicate 240 false, List.replicate 2 0, 0⟩
      (allEvents g g.combat.length) ∧
    activeLife.val = (seatAt g g.active).life.val + (ledger.gain.val[index g.active]!).val ∧
    defenderLife.val = (seatAt g (Foundation.other g.active)).life.val +
      (ledger.gain.val[index (Foundation.other g.active)]!).val - ledger.face.val ∧
    Marked (TwoDeck.atPlayer (hurtSeats g activeLife defenderLife) .one) m0 ledger.damage ∧
    Marked (TwoDeck.atPlayer (hurtSeats g activeLife defenderLife) .two) m1 ledger.damage ∧
    Killed m0 out0 ledger.deathtouch ∧ Killed m1 out1 ledger.deathtouch ∧
    r = {g with seats := (hurtSeats g activeLife defenderLife).set 0#usize out0 |>.set 1#usize out1
                outcome := if defenderLife = 0#u16 then some {winner := g.active, reason := .Life} else g.outcome}

theorem hurt_properties (g : Game) (a d : U16) (p : Player) :
    let s := TwoDeck.atPlayer (hurtSeats g a d) (TwoDeck.player p)
    s.board = (seatAt g p).board ∧ s.graveyard = (seatAt g p).graveyard := by
  cases ha : g.active <;> cases p <;>
    simp [hurtSeats, credited, ha, seatAt, TwoDeck.atPlayer, TwoDeck.player, Foundation.other,
      idx, Array.set_val_eq, List.getElem_set]

theorem overwrite_seats (ss : Array Seat 2#usize) (m0 m1 out0 out1 : Seat) :
    (((ss.set 0#usize m0).set 1#usize m1).set 0#usize out0).set 1#usize out1 =
      (ss.set 0#usize out0).set 1#usize out1 := by
  apply Aeneas.Std.Array.ext
  simp only [Array.set_val_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_set]
    split_ifs <;> rfl

theorem both_seats (ss : Array Seat 2#usize) (s0 s1 : Seat) (P : Seat → Prop)
    (h0 : P s0) (h1 : P s1) :
    ∀ i : Fin 2, P (((ss.set 0#usize s0).set 1#usize s1).val[i.val]) := by
  intro i
  fin_cases i
  · simpa [Array.set_val_eq] using h0
  · simpa [Array.set_val_eq] using h1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
@[step] theorem resolve (g : Game) (h : Domain g) :
    Game.resolve_damage_step g ⦃ r => Effect g r ⦄ := by
  have bounds : ∀ player, ∀ p ∈ (seatAt g player).board.val, PermanentToughness.Bounds p := by
    intro player p hp
    have old := h.toughnessBudget player p hp
    exact LegacyCharacteristics.toughness p (h.physical player p hp) (h.counters player p hp) old.1 old.2
  unfold Game.resolve_damage_step
  step with AdvancedLedger.new_refines as ⟨initial,hinitial⟩
  simp only [index_exact, Foundation.player_other_refines, bind_ok]
  have hinit : Bounded (abstract initial) 0 := by simp [hinitial, Bounded]
  step with accumulate g h.toDomain h.combat_bound h.entries initial hinit as ⟨ledger,hledger,hbound⟩
  have hcap : 1863*g.combat.length ≤ 44712 := by have := h.combat_bound; omega
  have hgb : ∀ p, (ledger.gain.val[(idx p).val]!).val ≤ 200 := by
    intro p
    have hb := AdvancedBudget.gain_bound g h.attackers h.blockers h.powers h.assignedPower p
    rw [hinitial] at hledger
    rw [← hledger] at hb
    have hi : index p < ledger.gain.val.length := by cases p <;> simp [index]
    have he : (idx p).val = index p := by cases p <;> rfl
    simpa [abstract, he, List.getElem?_eq_getElem hi] using hb
  have hac := idx_bound g.active
  have hdc := idx_bound (Foundation.other g.active)
  step as ⟨gainA,hgainA⟩
  step as ⟨seatA,hseatA⟩
  have hseatAeq : seatA = seatAt g g.active := by
    cases ha : g.active <;> simpa [idx, ha, seatAt, TwoDeck.atPlayer, TwoDeck.player] using hseatA
  have hgainAval : gainA.val = (ledger.gain.val[(idx g.active).val]!).val := by
    have hi : (idx g.active).val < ledger.gain.val.length := by simpa using idx_bound g.active
    simp [hgainA, List.getElem?_eq_getElem hi]
  have hsafeA : seatA.life.val + gainA.val ≤ 65535 := by
    have := h.life g.active; have := hgb g.active; rw [hseatAeq, hgainAval]; omega
  step as ⟨activeLife,hactiveLife⟩
  step as ⟨oldA,backA,holdA,hbackA⟩
  have holdAeq : oldA = seatAt g g.active := by
    cases ha : g.active <;> simpa [idx, ha, seatAt, TwoDeck.atPlayer, TwoDeck.player] using holdA
  simp only [hbackA, holdAeq]
  step as ⟨seatD,hseatD⟩
  have hseatDeq : seatD = seatAt g (Foundation.other g.active) := by
    cases ha : g.active <;>
      simp [hseatD, idx, ha, Foundation.other, Array.set_val_eq, List.getElem_set, seatAt, TwoDeck.atPlayer, TwoDeck.player]
  step as ⟨gainD,hgainD⟩
  have hgainDval : gainD.val = (ledger.gain.val[(idx (Foundation.other g.active)).val]!).val := by
    have hi : (idx (Foundation.other g.active)).val < ledger.gain.val.length := by simpa using idx_bound (Foundation.other g.active)
    simp [hgainD, List.getElem?_eq_getElem hi]
  have hsafeD : seatD.life.val + gainD.val ≤ 65535 := by
    have := h.life (Foundation.other g.active); have := hgb (Foundation.other g.active)
    rw [hseatDeq, hgainDval]; omega
  step as ⟨creditedD,hcreditedD⟩
  obtain ⟨defenderLife,hdefenderLife,hdefenderVal⟩ := Foundation.engine_life_refines creditedD ledger.face
  rw [hdefenderLife]
  simp only [bind_ok]
  step as ⟨oldD,backD,holdD,hbackD⟩
  have holdDeq : oldD = seatAt g (Foundation.other g.active) := by
    cases ha : g.active <;>
      simp [holdD, idx, ha, Foundation.other, Array.set_val_eq, List.getElem_set, seatAt, TwoDeck.atPlayer, TwoDeck.player]
  simp only [hbackD, holdDeq]
  change (do
    let (s2, back1) ← Array.index_mut_usize (hurtSeats g activeLife defenderLife) 0#usize
    let s3 ← Seat.mark_damage s2 ledger.damage
    let a6 := back1 s3
    let (s4, back2) ← Array.index_mut_usize a6 1#usize
    let s5 ← Seat.mark_damage s4 ledger.damage
    let a7 := back2 s5
    let after ← triggers.Game.remove_lethal_with_triggers {g with seats := a7} ledger.deathtouch
    let last ← Array.index_usize after.seats (idx (Foundation.other g.active))
    if last.life = 0#u16 then .ok {after with outcome := some {winner := after.active, reason := .Life}}
    else .ok after) ⦃ r => Effect g r ⦄
  have hsafety : ∀ p, ∀ q ∈ (seatAt g p).board.val,
      q.damage.val + CombatMark.amount ledger.damage q.id.val ≤ 65535 := by
    intro p q hq
    have hb := get_bound hbound.1 q.id.val
    have hi : q.id.val < ledger.damage.val.length := by rw [Array.property]; have := h.ids p q hq; scalar_tac
    have he : (abstract ledger).damage[q.id.val]! = CombatMark.amount ledger.damage q.id.val := by
      simp [abstract, CombatMark.amount, List.getElem?_eq_getElem hi]
    rw [he] at hb
    have hm := h.marked_bound p q hq
    omega
  step as ⟨s0, back0, hs0, hb0⟩
  have hboard0 : s0.board = (seatAt g .One).board := by
    simpa [hs0, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g activeLife defenderLife .One).1
  have hgrave0 : s0.graveyard = (seatAt g .One).graveyard := by
    simpa [hs0, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g activeLife defenderLife .One).2
  step with mark_checked s0 ledger.damage (by rw [hboard0]; exact h.boards .One)
    (by rw [hboard0]; exact h.ids .One) (by rw [hboard0]; exact hsafety .One) as ⟨m0, hm0life, hm0hand, hm0lib, hm0grave, hm0board⟩
  simp only [hb0]
  step as ⟨s1, back1, hs1, hb1⟩
  have hs1eq : s1 = (TwoDeck.atPlayer (hurtSeats g activeLife defenderLife) .two) := by
    simp [hs1, Array.set_val_eq, List.getElem_set, TwoDeck.atPlayer]
  have hboard1 : s1.board = (seatAt g .Two).board := by
    simpa [hs1eq, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g activeLife defenderLife .Two).1
  have hgrave1 : s1.graveyard = (seatAt g .Two).graveyard := by
    simpa [hs1eq, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g activeLife defenderLife .Two).2
  step with mark_checked s1 ledger.damage (by rw [hboard1]; exact h.boards .Two)
    (by rw [hboard1]; exact h.ids .Two) (by rw [hboard1]; exact hsafety .Two) as ⟨m1, hm1life, hm1hand, hm1lib, hm1grave, hm1board⟩
  have hm0' : Marked s0 m0 ledger.damage := ⟨hm0life,hm0hand,hm0lib,hm0grave,hm0board⟩
  have hm1' : Marked s1 m1 ledger.damage := ⟨hm1life,hm1hand,hm1lib,hm1grave,hm1board⟩
  simp only [hb1]
  let markedGame := {g with seats := ((hurtSeats g activeLife defenderLife).set 0#usize m0).set 1#usize m1}
  have boards : ∀ i : Fin 2, (markedGame.seats[i.val]'(by simpa using i.isLt)).board.length ≤ 40 := by
    apply both_seats (hurtSeats g activeLife defenderLife) m0 m1 (fun s => s.board.length ≤ 40)
    · exact hm0'.bound (by rw [hboard0]; exact h.boards .One)
    · exact hm1'.bound (by rw [hboard1]; exact h.boards .Two)
  have cards : ∀ i : Fin 2, ∀ p ∈ (markedGame.seats[i.val]'(by simpa using i.isLt)).board.val, p.card.val < 52 := by
    apply both_seats (hurtSeats g activeLife defenderLife) m0 m1 (fun s => ∀ p ∈ s.board.val, p.card.val < 52)
    · exact hm0'.cards (by rw [hboard0]; exact h.cards .One)
    · exact hm1'.cards (by rw [hboard1]; exact h.cards .Two)
  have ids : ∀ i : Fin 2, ∀ p ∈ (markedGame.seats[i.val]'(by simpa using i.isLt)).board.val, p.id.val < 80 := by
    apply both_seats (hurtSeats g activeLife defenderLife) m0 m1 (fun s => ∀ p ∈ s.board.val, p.id.val < 80)
    · exact hm0'.ids (by rw [hboard0]; exact h.ids .One)
    · exact hm1'.ids (by rw [hboard1]; exact h.ids .Two)
  have toughness : ∀ i : Fin 2, ∀ p ∈ (markedGame.seats[i.val]'(by simpa using i.isLt)).board.val,
      PermanentToughness.Bounds p := by
    apply both_seats (hurtSeats g activeLife defenderLife) m0 m1 (fun s => ∀ p ∈ s.board.val, PermanentToughness.Bounds p)
    · exact hm0'.toughness (by rw [hboard0]; exact bounds .One)
    · exact hm1'.toughness (by rw [hboard1]; exact bounds .Two)
  rw [TriggerLegacyDeaths.removal_eq markedGame ledger.deathtouch boards cards ids
    (fun i p hp => PermanentToughness.succeeds p (by have := cards i p hp; omega) (toughness i p hp))]
  simp [markedGame,Array.set_val_eq]
  step with AdvancedDeaths.remove_checked m0 ledger.deathtouch (hm0'.bound (by rw [hboard0]; exact h.boards .One))
    (by rw [hm0'.graveyard, hgrave0]; exact h.graves .One)
    (hm0'.cards (by rw [hboard0]; exact h.cards .One))
    (hm0'.ids (by rw [hboard0]; exact h.ids .One))
    (hm0'.toughness (by rw [hboard0]; exact bounds .One)) as ⟨out0, ho0life, ho0hand, ho0lib, ho0grave, ho0board⟩
  have hout0 : Killed m0 out0 ledger.deathtouch := ⟨ho0life,ho0hand,ho0lib,ho0grave,ho0board,
    hm0'.plain (by rw [hboard0]; exact fun p hp => ⟨h.physical .One p hp,h.counters .One p hp⟩)⟩
  step with AdvancedDeaths.remove_checked m1 ledger.deathtouch (hm1'.bound (by rw [hboard1]; exact h.boards .Two))
    (by rw [hm1'.graveyard, hgrave1]; exact h.graves .Two)
    (hm1'.cards (by rw [hboard1]; exact h.cards .Two))
    (hm1'.ids (by rw [hboard1]; exact h.ids .Two))
    (hm1'.toughness (by rw [hboard1]; exact bounds .Two)) as ⟨out1, ho1life, ho1hand, ho1lib, ho1grave, ho1board⟩
  have hout1 : Killed m1 out1 ledger.deathtouch := ⟨ho1life,ho1hand,ho1lib,ho1grave,ho1board,
    hm1'.plain (by rw [hboard1]; exact fun p hp => ⟨h.physical .Two p hp,h.counters .Two p hp⟩)⟩
  step as ⟨last, hlast⟩
  have hlastlife : last.life = defenderLife := by
    cases ha : g.active <;>
      simp [hlast, Array.set_val_eq, List.getElem_set, idx, Foundation.other,
        hout0.life, hout1.life, hm0'.life, hm1'.life, hs0, hs1eq, hurtSeats, credited, ha, seatAt,
        TwoDeck.atPlayer, TwoDeck.player]
  rw [hlastlife]
  split <;> rename_i hbranch
  all_goals simp only [WP.spec_ok]
  all_goals
    refine ⟨ledger,activeLife,defenderLife,m0,m1,out0,out1,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [hinitial] using hledger
    · rw [hactiveLife, hseatAeq, hgainAval]
      cases g.active <;> rfl
    · rw [hdefenderVal, hcreditedD, hseatDeq, hgainDval]
      cases g.active <;> rfl
    · simpa [hs0, TwoDeck.atPlayer] using hm0'
    · simpa [hs1eq] using hm1'
    · exact hout0
    · exact hout1
    · rw [overwrite_seats]
      simp only [hbranch, ↓reduceIte]

#print axioms resolve
end AdvancedResolve
