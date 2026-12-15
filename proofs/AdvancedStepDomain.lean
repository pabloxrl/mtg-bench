import AdvancedNoncombat
import AdvancedClock

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedStepDomain
open AdvancedResolve AdvancedPreservation AdvancedNoncombat AdvancedLedger AdvancedAccumulate AdvancedSurvivors

def Land (p : Permanent) : Prop := p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19

theorem marked_land_bound {s r : Seat} {damage : Array U16 80#usize}
    (h : Marked s r damage)
    (hb : ∀ p ∈ s.board.val, p.damage.val ≤ 240)
    (hz : ∀ p ∈ s.board.val, Land p → CombatMark.amount damage p.id.val = 0) :
    ∀ p ∈ r.board.val, Land p → p.damage.val ≤ 240 := by
  intro p hp hland
  obtain ⟨q,hq,he⟩ := marked_origin h p hp
  have hcard := congrArg TwoDeck.Permanent.card he
  have hdamage := congrArg TwoDeck.Permanent.damage he
  change p.card.val = q.card.val at hcard
  change p.damage.val = q.damage.val + CombatMark.amount damage q.id.val at hdamage
  have hqland : Land q := by simpa [Land, hcard] using hland
  rw [hz q hq hqland, Nat.add_zero] at hdamage
  rw [hdamage]
  exact hb q hq

theorem effect_marked_bound {g r : Game} (heffect : Effect g r) (h : AdvancedResolve.Domain g)
    (houtside : ∀ player, ∀ p ∈ (board g player).val, Land p → Outside g p.id) :
    ∀ player, ∀ p ∈ (board r player).val, p.damage.val ≤ 240 := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := heffect
  have hzero : ∀ player, ∀ p ∈ (board g player).val, Land p → CombatMark.amount ledger.damage p.id.val = 0 := by
    intro player p hp hl
    have hi := h.ids player p hp
    have hz := zero_damage g p.id hi (houtside player p hp hl)
    rw [← hledger] at hz
    have hil : p.id.val < ledger.damage.val.length := by simpa using hi
    simpa [abstract, CombatMark.amount, List.getElem?_eq_getElem hil] using hz
  have hboard0 : (TwoDeck.atPlayer (hurtSeats g al dl) .one).board = board g .One := (hurt_properties g al dl .One).1
  have hboard1 : (TwoDeck.atPlayer (hurtSeats g al dl) .two).board = board g .Two := (hurt_properties g al dl .Two).1
  have hl0 := marked_land_bound hm0 (by rw [hboard0]; exact h.marked_bound .One)
    (by rw [hboard0]; exact hzero .One)
  have hl1 := marked_land_bound hm1 (by rw [hboard1]; exact h.marked_bound .Two)
    (by rw [hboard1]; exact hzero .Two)
  have ho0b := killed_marked_bound ho0 (hm0.cards (by rw [hboard0]; exact h.cards .One)) hl0
  have ho1b := killed_marked_bound ho1 (hm1.cards (by rw [hboard1]; exact h.cards .Two)) hl1
  intro player
  cases player <;> simp only [hr, board, TwoDeck.player, TwoDeck.atPlayer, Array.set_val_eq, List.getElem_set]
  · simpa using ho0b
  · simpa using ho1b

theorem effect_combat {g r : Game} (h : Effect g r) : r.combat = g.combat := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  rfl

/-- The second extracted resolution call receives established board, allocation,
    graveyard and numeric preconditions from the first checked step and pruning. -/
theorem second_domain {g first second : Game} (h : AdvancedResolve.Domain g)
    (hlife : AdvancedClock.LifeValid g) (ht : 1 ≤ g.turn.val) (hmax : g.turn.val ≤ 83)
    (hp : g.phase = .Damage) (hearly : g.first_damage_step = true)
    (hsnapshot : g.early_participants.val ≠ [])
    (hcapacity : ∀ p, (seatAt g p).graveyard.length + (seatAt g p).board.length ≤ 40)
    (houtside : ∀ player, ∀ p ∈ (board g player).val, Land p → Outside g p.id)
    (hblocks : AdvancedBudget.blockersCount g g.combat.length ≤ 40)
    (hassign : ∀ c ∈ g.combat.val, c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 5)
    (heffect : Effect g first)
    (hframe : second = {AdvancedClock.nextStep first with combat := second.combat})
    (hretained : second.combat.val.map TwoDeck.combat =
      AdvancedSurvivors.entries (AdvancedClock.nextStep first) first.combat.val) :
    AdvancedResolve.Domain second ∧ AdvancedClock.LifeValid second := by
  have hbasic := effect_basic_domain heffect h.toDomain
  have hbasic2 : AdvancedAccumulate.Domain second := by
    rw [hframe]
    exact ⟨hbasic.boards, hbasic.unique, hbasic.cards, hbasic.ids⟩
  have hfirstcombat := effect_combat heffect
  have hnextcombat : (AdvancedClock.nextStep first).combat = g.combat := hfirstcombat
  have hgrowth := effect_gain_bound heffect h.toDomain h.combat_bound hblocks
    (fun c hc => ⟨(h.entries c hc).2.1,hassign c hc⟩)
  have hlifenext := AdvancedClock.early_preserves heffect hlife hp hearly hsnapshot hgrowth
  have hlife2 := AdvancedClock.combat_frame hframe hlifenext
  have hturn : second.turn = g.turn := by
    rw [hframe]
    exact (AdvancedClock.effect_frames heffect).1
  have hlifebound := AdvancedClock.life_domain second hlife2 (by simpa [hturn] using ht) (by simpa [hturn] using hmax)
  have hseat : ∀ p, seatAt second p = seatAt first p := by intro p; rw [hframe]; rfl
  have hcap2 : ∀ p, (seatAt second p).graveyard.length + (seatAt second p).board.length ≤ 40 := by
    intro p
    rw [hseat, effect_capacity heffect]
    exact hcapacity p
  have hmarked := effect_marked_bound heffect h houtside
  have hbounds := retained_bounds (AdvancedClock.nextStep first) second hframe hretained
    (by simpa [hnextcombat] using h.combat_bound)
    (by intro c hc; rw [hnextcombat] at hc; exact (h.entries c hc).1)
  refine ⟨⟨hbasic2, ?_, hlifebound, ?_, hbounds.1, ?_⟩, hlife2⟩
  · intro p
    have hc := hcap2 p
    omega
  · intro player p hp
    change p ∈ (seatAt second player).board.val at hp
    rw [hseat] at hp
    exact hmarked player p hp
  · intro c hc
    obtain ⟨hb,he,hp,hs⟩ := hbounds.2 c hc
    refine ⟨hb,he,by omega,?_⟩
    intro n hn
    have hm : c.assigned.val[n].val ∈ c.assigned.val.map UScalar.val := List.mem_map.mpr ⟨_,List.getElem_mem hn,rfl⟩
    have hsum : c.assigned.val[n].val ≤ CombatAllocation.total c.assigned.val :=
      List.single_le_sum (by intros; omega) _ hm
    omega

end AdvancedStepDomain
