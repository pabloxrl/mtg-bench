import AdvancedResolve
import SharedCombatCost
import SharedCombatMark
import TriggerDeathRemoval

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatResolve
open CombatMark AdvancedEvents AdvancedLedger AdvancedSurvivors
open AdvancedResolve (Marked seatAt idx idx_bound index_exact hurtSeats hurt_properties both_seats)

theorem marked_bound {initial after damage} (h : Marked initial after damage)
    (hb : initial.board.length ≤ 240) : after.board.length ≤ 240 := by
  have he := congrArg List.length h.board
  simp only [List.length_map] at he
  change after.board.val.length ≤ 240
  change initial.board.val.length ≤ 240 at hb
  omega

theorem marked_cards {initial after damage} (h : Marked initial after damage)
    (hc : ∀ p ∈ initial.board.val, p.card.val < 60) :
    ∀ p ∈ after.board.val, p.card.val < 60 := by
  intro p hp
  have hm : TwoDeck.permanent p ∈ initial.board.val.map (marked damage) := by
    rw [← h.board]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  have hec := congrArg TwoDeck.Permanent.card he
  change q.card.val = p.card.val at hec
  rw [← hec]; exact hc q hq


theorem marked_ids {initial after damage} (h : Marked initial after damage)
    (hi : ∀ p ∈ initial.board.val, p.id.val < 240) :
    ∀ p ∈ after.board.val, p.id.val < 240 := by
  intro p hp
  have hm : TwoDeck.permanent p ∈ initial.board.val.map (marked damage) := by
    rw [← h.board]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  have hei := congrArg TwoDeck.Permanent.id he
  change q.id.val = p.id.val at hei
  rw [← hei]; exact hi q hq

structure Domain (g : Game) : Prop extends SharedCombatBlockers.Domain g where
  toughness : ∀ player, ∀ p ∈ (seatAt g player).board.val, PermanentToughness.Bounds p
  graves : ∀ player, (seatAt g player).graveyard.length ≤ 40
  life : ∀ player, (seatAt g player).life.val ≤ 40000
  marks : ∀ player, ∀ p ∈ (seatAt g player).board.val, p.damage.val ≤ 647
  combats : g.combat.length ≤ 240
  entries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240 ∧
      c.assigned.length = c.blockers.length ∧ c.assigned_player.val ≤ 41 ∧
      ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 41
  attackers : (g.combat.val.map Combat.attacker).Nodup
  blockers : (SharedCombatBudget.blockerIds g g.combat.length).Nodup
  powers : ∀ player, ((board g player).val.map SharedCombatBudget.effectivePower).sum ≤ 214
  assignedPower : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
    c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ SharedCombatBudget.potential g g.active c.attacker
  pendingRoom : g.triggers.pending.length + g.seats[0].board.length + g.seats[1].board.length < Usize.max

def Effect (g r : Game) : Prop :=
  ∃ (ledger : DamageLedger) (activeLife defenderLife : U16) (m0 m1 : Seat) (cleared : Game),
    abstract ledger = record ⟨List.replicate 240 0,List.replicate 240 false,List.replicate 2 0,0⟩
      (SharedCombatAccumulate.allEvents g g.combat.length) ∧
    activeLife.val = (seatAt g g.active).life.val + (ledger.gain.val[index g.active]!).val ∧
    defenderLife.val = (seatAt g (Foundation.other g.active)).life.val +
      (ledger.gain.val[index (Foundation.other g.active)]!).val - ledger.face.val ∧
    Marked (TwoDeck.atPlayer (hurtSeats g activeLife defenderLife) .one) m0 ledger.damage ∧
    Marked (TwoDeck.atPlayer (hurtSeats g activeLife defenderLife) .two) m1 ledger.damage ∧
    TriggerDeathRemoval.Effect
      {g with seats := ((hurtSeats g activeLife defenderLife).set 0#usize m0).set 1#usize m1}
      cleared ledger.deathtouch ∧
    r = if defenderLife = 0#u16 then
      {cleared with outcome := some {winner := cleared.active,reason := .Life}} else cleared

private theorem replaced_room (g : Game) (seats : Array Seat 2#usize) (s0 s1 : Seat)
    (zero : s0.board.length = g.seats[0].board.length)
    (one : s1.board.length = g.seats[1].board.length)
    (room : g.triggers.pending.length + g.seats[0].board.length + g.seats[1].board.length < Usize.max) :
    let next : Game := {g with seats := (seats.set 0#usize s0).set 1#usize s1}
    next.triggers.pending.length + next.seats.val[0].board.length + next.seats.val[1].board.length < Usize.max := by
  simpa [Array.set_val_eq,zero,one] using room

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
@[step] theorem resolve (g : Game) (h : Domain g) :
    Game.resolve_damage_step g ⦃ r => Effect g r ⦄ := by
  have bounds := h.toughness
  unfold Game.resolve_damage_step
  step with AdvancedLedger.new_refines as ⟨initial,hinitial⟩
  simp only [index_exact, Foundation.player_other_refines, bind_ok]
  have hinit : Bounded (abstract initial) 0 := by simp [hinitial, Bounded]
  step with SharedCombatAccumulate.accumulate g h.toDomain h.combats
    (SharedCombatCost.bounded g h.attackers h.blockers h.powers h.assignedPower) h.entries initial hinit as ⟨ledger,hledger,hbound⟩
  have hgb : ∀ p, (ledger.gain.val[(idx p).val]!).val ≤ 214 := by
    intro p
    have hb := SharedCombatBudget.gain_bound g h.attackers h.blockers h.powers h.assignedPower p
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
    have hm := h.marks p q hq
    omega
  step as ⟨s0, back0, hs0, hb0⟩
  have hboard0 : s0.board = (seatAt g .One).board := by
    simpa [hs0, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g activeLife defenderLife .One).1
  have hgrave0 : s0.graveyard = (seatAt g .One).graveyard := by
    simpa [hs0, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g activeLife defenderLife .One).2
  step with SharedCombatMark.mark_checked s0 ledger.damage (by rw [hboard0]; exact h.boards .One)
    (by rw [hboard0]; exact h.ids .One) (by rw [hboard0]; exact hsafety .One) as ⟨m0, hm0life, hm0hand, hm0lib, hm0grave, hm0board⟩
  simp only [hb0]
  step as ⟨s1, back1, hs1, hb1⟩
  have hs1eq : s1 = (TwoDeck.atPlayer (hurtSeats g activeLife defenderLife) .two) := by
    simp [hs1, Array.set_val_eq, List.getElem_set, TwoDeck.atPlayer]
  have hboard1 : s1.board = (seatAt g .Two).board := by
    simpa [hs1eq, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g activeLife defenderLife .Two).1
  have hgrave1 : s1.graveyard = (seatAt g .Two).graveyard := by
    simpa [hs1eq, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g activeLife defenderLife .Two).2
  step with SharedCombatMark.mark_checked s1 ledger.damage (by rw [hboard1]; exact h.boards .Two)
    (by rw [hboard1]; exact h.ids .Two) (by rw [hboard1]; exact hsafety .Two) as ⟨m1, hm1life, hm1hand, hm1lib, hm1grave, hm1board⟩
  have hm0' : Marked s0 m0 ledger.damage := ⟨hm0life,hm0hand,hm0lib,hm0grave,hm0board⟩
  have hm1' : Marked s1 m1 ledger.damage := ⟨hm1life,hm1hand,hm1lib,hm1grave,hm1board⟩
  simp only [hb1]
  let markedGame := {g with seats := ((hurtSeats g activeLife defenderLife).set 0#usize m0).set 1#usize m1}
  have boards : ∀ i : Fin 2, (markedGame.seats[i.val]'(by simpa using i.isLt)).board.length ≤ 240 := by
    apply both_seats (hurtSeats g activeLife defenderLife) m0 m1 (fun s => s.board.length ≤ 240)
    · exact marked_bound hm0' (by rw [hboard0]; exact h.boards .One)
    · exact marked_bound hm1' (by rw [hboard1]; exact h.boards .Two)
  have cards : ∀ i : Fin 2, ∀ p ∈ (markedGame.seats[i.val]'(by simpa using i.isLt)).board.val, p.card.val < 60 := by
    apply both_seats (hurtSeats g activeLife defenderLife) m0 m1 (fun s => ∀ p ∈ s.board.val, p.card.val < 60)
    · exact marked_cards hm0' (by rw [hboard0]; exact h.cards .One)
    · exact marked_cards hm1' (by rw [hboard1]; exact h.cards .Two)
  have ids : ∀ i : Fin 2, ∀ p ∈ (markedGame.seats[i.val]'(by simpa using i.isLt)).board.val, p.id.val < 240 := by
    apply both_seats (hurtSeats g activeLife defenderLife) m0 m1 (fun s => ∀ p ∈ s.board.val, p.id.val < 240)
    · exact marked_ids hm0' (by rw [hboard0]; exact h.ids .One)
    · exact marked_ids hm1' (by rw [hboard1]; exact h.ids .Two)
  have toughness : ∀ i : Fin 2, ∀ p ∈ (markedGame.seats[i.val]'(by simpa using i.isLt)).board.val,
      PermanentToughness.Bounds p := by
    apply both_seats (hurtSeats g activeLife defenderLife) m0 m1 (fun s => ∀ p ∈ s.board.val, PermanentToughness.Bounds p)
    · exact hm0'.toughness (by rw [hboard0]; exact bounds .One)
    · exact hm1'.toughness (by rw [hboard1]; exact bounds .Two)
  have lengths0 : m0.board.length = g.seats[0].board.length := by
    have same := congrArg List.length hm0'.board
    simp only [List.length_map] at same
    change m0.board.length = s0.board.length at same
    rw [hboard0] at same
    exact same
  have lengths1 : m1.board.length = g.seats[1].board.length := by
    have same := congrArg List.length hm1'.board
    simp only [List.length_map] at same
    change m1.board.length = s1.board.length at same
    rw [hboard1] at same
    exact same
  have room := replaced_room g (hurtSeats g activeLife defenderLife) m0 m1 lengths0 lengths1 h.pendingRoom
  have graves : ∀ i : Fin 2, (markedGame.seats.val[i.val]'(by simpa using i.isLt)).graveyard.length ≤ 40 := by
    intro i
    fin_cases i <;> simp [markedGame,Array.set_val_eq]
    · rw [hm0'.graveyard,hgrave0]; exact h.graves .One
    · rw [hm1'.graveyard,hgrave1]; exact h.graves .Two
  step with TriggerDeathRemoval.removes markedGame ledger.deathtouch room boards graves cards ids toughness
    as ⟨cleared,removed⟩
  step as ⟨last,hlast⟩
  have hlastlife : last.life = defenderLife := by
    obtain ⟨batch,out0,out1,pending,h0,h1,state⟩ := removed
    cases active : g.active <;>
      simp [hlast,state,markedGame,Array.set_val_eq,idx,Foundation.other,h0.1,h1.1,
        hm0'.life,hm1'.life,hs0,hs1eq,hurtSeats,AdvancedResolve.credited,active,seatAt,
        TwoDeck.atPlayer,TwoDeck.player]
  rw [hlastlife]
  split <;> rename_i branch
  all_goals simp only [WP.spec_ok]
  all_goals
    refine ⟨ledger,activeLife,defenderLife,m0,m1,cleared,?_,?_,?_,?_,?_,removed,?_⟩
    · simpa [hinitial] using hledger
    · rw [hactiveLife,hseatAeq,hgainAval]
      cases g.active <;> rfl
    · rw [hdefenderVal,hcreditedD,hseatDeq,hgainDval]
      cases g.active <;> rfl
    · simpa [hs0,TwoDeck.atPlayer] using hm0'
    · simpa [hs1eq] using hm1'
    · simp [branch]

#print axioms resolve
end SharedCombatResolve
