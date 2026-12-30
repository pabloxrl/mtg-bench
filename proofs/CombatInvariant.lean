import CombatBlocks
import CombatAPI
import DeploymentInvariant

open Aeneas Aeneas.Std mtg_engine

namespace CombatInvariant
open DeploymentInvariant DeploymentAPI CombatAPI

abbrev Inv := DeploymentInvariant.Inv

theorem combat_bound {decks g} (h : Inv decks g) : g.combat.length ≤ 40 := by
  have hl := CombatState.combat_length h.valid
  have hb := (h.valid.1 (TwoDeck.player g.active)).2.2.2.2.2.1
  simp only [TwoDeck.abstract, TwoDeck.seat, List.length_map] at hl hb
  exact le_trans hl hb

theorem attack_domain {decks g} (h : Inv decks g)
    (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none) : AttackDomain g := by
  have sv := h.valid.1 (TwoDeck.player g.actor)
  refine ⟨combat_bound h, point, hp, ho, ?_, ?_, h.triggers_empty⟩
  · simpa [TwoDeck.abstract, TwoDeck.seat] using sv.2.2.2.2.2.1
  · intro p hp
    have he := sv.2.2.2.2.2.2 (TwoDeck.permanent p) (by
      exact List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact he.1

theorem actor_active {decks g} (h : Inv decks g)
    (hp : g.phase = .Attack) (point : g.priority_point = none) : g.actor = g.active := by
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h14,_,_,_,_,_,_,_⟩
  have he := (h14 (by simp [TwoDeck.abstract, TwoDeck.phase, hp])
    (by simp [TwoDeck.abstract, TwoDeck.phase, hp])).2
  have he' : TwoDeck.player g.actor = TwoDeck.player g.active := by
    simpa [TwoDeck.abstract, TwoDeck.phase, hp, point] using he
  cases ha : g.actor <;> cases hb : g.active <;> simp_all [TwoDeck.player]

theorem board_id_unique {decks g} (h : Inv decks g) (player : Player)
    (a b : Permanent)
    (ha : a ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val)
    (hb : b ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val)
    (hid : a.id = b.id) : a = b := by
  have he := CombatState.id_unique h.valid (TwoDeck.player player)
    (TwoDeck.permanent a) (TwoDeck.permanent b)
    (List.mem_map.mpr ⟨a, ha, rfl⟩) (List.mem_map.mpr ⟨b, hb, rfl⟩)
    (by simpa [TwoDeck.permanent, hid])
  exact CombatMark.permanent_injective he

theorem flying_domain {decks g} (h : Inv decks g) : FlyingLegality.Domain g := by
  have sv := h.valid.1 (TwoDeck.player g.active)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [TwoDeck.abstract, TwoDeck.seat] using sv.2.2.2.2.2.1
  · intro p hp
    exact (sv.2.2.2.2.2.2 (TwoDeck.permanent p) (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
  · intro a ha b hb hid
    exact board_id_unique h g.active a b ha hb hid
  · intro c hc
    have entry := (CombatState.entries h.valid (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)).1
    obtain ⟨a,ha,hid,_⟩ := entry
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    refine ⟨p,hp,?_⟩
    have he : p.id.val = c.attacker.val := by simpa [TwoDeck.permanent,TwoDeck.combat] using hid
    scalar_tac

theorem block_domain {decks g} (h : Inv decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none) : BlockDomain g := by
  have sv := h.valid.1 (TwoDeck.player g.actor)
  refine ⟨flying_domain h, point, hp, ho, ?_, ?_, combat_bound h, ?_, h.triggers_empty⟩
  · simpa [TwoDeck.abstract, TwoDeck.seat] using sv.2.2.2.2.2.1
  · intro p hp
    exact (sv.2.2.2.2.2.2 (TwoDeck.permanent p) (List.mem_map.mpr ⟨p, hp, rfl⟩)).1
  · intro c hc
    have hcm : TwoDeck.combat c ∈ (TwoDeck.abstract g).combat := List.mem_map.mpr ⟨c, hc, rfl⟩
    have hb := CombatState.blockers_length h.valid (TwoDeck.combat c) hcm
    have hl := (CombatState.entries h.valid (TwoDeck.combat c) hcm).2.1
    have hboard := (h.valid.1 (TwoDeck.other (TwoDeck.player g.active))).2.2.2.2.2.1
    simp only [TwoDeck.abstract, TwoDeck.combat, TwoDeck.seat, List.length_map] at hb hl hboard
    change c.blockers.val.length ≤ 40 ∧ c.assigned.val.length ≤ 40
    constructor <;> omega

theorem abstract_attack (g : Game) (n : Usize) (p : Permanent)
    (board : alloc.vec.Vec Permanent) (combat : alloc.vec.Vec Combat)
    (ha : g.actor = g.active) (physical : p.token = none) (hp : (seat g).board.val[n.val]? = some p)
    (hb : board.val = (seat g).board.val.set n.val {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance})
    (hc : combat.val = g.combat.val ++ [CombatAPI.newCombat p.id]) :
    TwoDeck.abstract {g with seats := g.seats.set (OpeningTransition.actorIndex g.actor) {seat g with board}, combat} =
      CombatState.attack (TwoDeck.abstract g) n.val (TwoDeck.permanent p) := by
  have ht := CombatState.tap_single ((seat g).board.val.map TwoDeck.permanent) n.val
    (TwoDeck.permanent p) (by simp [List.getElem?_map, hp])
  have he : board.val.map TwoDeck.permanent =
      CombatState.attackTap ((seat g).board.val.map TwoDeck.permanent) [n.val] := by
    rw [ht, hb, List.map_set]
    simp [PermanentKeywords.intrinsic,physical,CombatState.attackTap,TwoDeck.permanent,
      SpellCharacteristics.grants,Keywords.characteristics]
  cases hpa : g.actor <;> have hap := ha.symm.trans hpa
  all_goals
    simp only [TwoDeck.abstract, CombatState.attack]
    congr 1
    all_goals try simp only [hpa, hap]
    · funext player
      cases player <;>
        simp [TwoDeck.seat, TwoDeck.atPlayer, TwoDeck.player, seat, OpeningRound.get,
          OpeningTransition.actorFin, OpeningTransition.actorIndex, hpa, hap, Array.set_val_eq,
          CombatState.tapSeat]
      all_goals simpa [seat, OpeningRound.get, OpeningTransition.actorFin,
        OpeningTransition.actorIndex, hpa] using he
    · simp [hc, TwoDeck.combat, CombatAPI.newCombat, TwoDeck.permanent]

theorem attack_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none) (id : U8)
    (hm : Action.Attack id ∈ attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have ha := actor_active h hp point
  have hm' : Action.Attack id ∈ CombatMenus.attacks g.combat.val (seat g).board.val := by simpa [attackMenu] using hm
  obtain ⟨a, ham, hid, hal, hat, has, hfresh⟩ := (CombatMenus.attack_mem _ _ _).mp hm'
  apply WP.spec_mono (CombatAPI.attack g (attack_domain h hp point ho) id (combat_bound h) hm)
  rintro ⟨result, g'⟩ ⟨hr, n, p, board, combat, hn, hnp, hpid, hb, hc, rfl⟩
  have hpm : p ∈ (seat g).board.val := List.mem_of_getElem? hnp
  have hpa : p = a := board_id_unique h g.actor p a (by simpa using hpm)
    (by simpa using ham) (hpid.trans hid.symm)
  have plain := DeploymentInvariant.plain_at h g.actor p (by simpa using hpm)
  have haland : ¬ TwoDeck.land p.card.val := by
    rcases hal with token | land
    · simp [← hpa,plain.1] at token
    · simpa [← hpa,TwoDeck.land] using land
  have hab := abstract_attack g n p board combat ha plain.1 hnp hb (by simpa [hpid] using hc)
  refine ⟨hr, ?_, ?_, ?_, ?_, h.triggers_empty, ?_, h.legacy⟩
  · rw [hab]
    apply CombatState.attack_valid h.valid (by simp [TwoDeck.abstract, TwoDeck.phase, hp])
      (by simp [TwoDeck.abstract, ho]) n.val (TwoDeck.permanent p)
      (by simpa [TwoDeck.abstract, TwoDeck.seat, ← ha] using hn)
    · have hmap : ((seat g).board.val.map TwoDeck.permanent)[n.val]? = some (TwoDeck.permanent p) := by
        simp [List.getElem?_map, hnp]
      simpa [TwoDeck.abstract, TwoDeck.seat, ← ha] using (List.getElem?_eq_some_iff.mp hmap).2
    · simpa [CombatState.Eligible, TwoDeck.permanent, TwoDeck.land, hpa, SpellCharacteristics.grants, Keywords.characteristics, Keywords.haste] using And.intro haland (And.intro (by simpa [← hpa] using hat) (by simpa [← hpa,PermanentKeywords.intrinsic,plain.1,SpellCharacteristics.grants,Keywords.characteristics] using has))
    · simpa [TwoDeck.abstract, TwoDeck.combat, List.map_map, Function.comp_def, TwoDeck.permanent, hpa] using hfresh
  · rw [hab]
    exact CombatState.attack_budget _ _ _ h.budget
  · rw [hab]
    exact CombatState.attack_clock _ _ _ h.clock
  · apply SpellResourceAllocation.statistics_eq g _ h.resources
    · have stats : board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) =
          (seat g).board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) := by
        rw [hb,List.map_set]
        have read := (List.getElem?_eq_some_iff.mp hnp).2
        have hm : ((seat g).board.val.map
            (fun p => (p.temporary.power.val,p.temporary.toughness.val)))[n.val]'(by simpa using hn) =
            (p.temporary.power.val,p.temporary.toughness.val) := by simp [read]
        rw [← hm]
        exact List.set_getElem_self _
      cases actor : g.actor <;>
        simp [SpellResource.objects,OpeningTransition.actorIndex,Array.set_val_eq,
          List.map_append,stats,seat,OpeningRound.get,OpeningTransition.actorFin,actor] at stats ⊢
      all_goals assumption
    · cases actor : g.actor <;>
        simp [SpellResource.graveCredit,OpeningTransition.actorIndex,Array.set_val_eq,
          seat,OpeningRound.get,OpeningTransition.actorFin,actor]
  · have boardPlain : ∀ q ∈ board.val, q.token = none ∧ q.plus_one_counters.val ≤ 0 := by
      intro q hq
      rw [hb] at hq
      rcases List.mem_or_eq_of_mem_set hq with old | rfl
      · have oldPlain := DeploymentInvariant.plain_at h g.actor q (by simpa using old)
        exact ⟨oldPlain.1,by omega⟩
      · exact ⟨plain.1,by simpa using plain.2.le⟩
    constructor <;> intro i
    all_goals fin_cases i <;> cases actor : g.actor <;>
      simp [SpellPhysical.Physical,SpellCounterBound.Bounded,OpeningRound.get,
        OpeningTransition.actorIndex,actor,Array.set_val_eq]
    all_goals first
      | exact fun q hq => (boardPlain q hq).1
      | exact fun q hq => Nat.eq_zero_of_le_zero (boardPlain q hq).2
      | simpa using h.plain.1 0 | simpa using h.plain.1 1
      | simpa using h.plain.2 0 | simpa using h.plain.2 1


theorem abstract_finish_attacks (g : Game) :
    TwoDeck.abstract {g with actor := g.active, priority_point := some .AfterAttackers, priority := ⟨g.active, g.active, false⟩} =
      CombatState.finishAttacks (TwoDeck.abstract g) := by rfl

theorem finish_attacks_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.finish_attacks g (attack_domain h hp point ho))
  rintro ⟨result, g'⟩ ⟨hr, rfl⟩
  refine ⟨hr, ?_, ?_, ?_, ?_, h.triggers_empty, h.plain, h.legacy⟩
  · rw [abstract_finish_attacks]
    apply CombatState.finish_attacks_valid h.valid
    · simp [TwoDeck.abstract, TwoDeck.phase, hp]
    · simp [TwoDeck.abstract, ho]
  · rw [abstract_finish_attacks]
    exact CombatState.finish_attacks_budget _ h.budget
  · rw [abstract_finish_attacks]
    exact CombatState.finish_attacks_clock _ (by simp [TwoDeck.abstract, TwoDeck.phase, hp])
      (by simp [TwoDeck.abstract, point]) h.clock
  · exact SpellResourceAllocation.seats_eq _ _ h.resources rfl

theorem abstract_finish_blocks (g : Game) :
    TwoDeck.abstract {g with actor := g.active, priority_point := some .AfterBlockers, priority := ⟨g.active, g.active, false⟩} =
      CombatState.finishBlocks (TwoDeck.abstract g) := by rfl

theorem finish_block_declarations_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.finish_blocks g (block_domain h hp point ho))
  rintro ⟨result, g'⟩ ⟨hr, rfl⟩
  refine ⟨hr, ?_, ?_, ?_, ?_, h.triggers_empty, h.plain, h.legacy⟩
  · rw [abstract_finish_blocks]
    apply CombatState.finish_blocks_valid h.valid
    · simp [TwoDeck.abstract, TwoDeck.phase, hp]
    · simp [TwoDeck.abstract, ho]
  · rw [abstract_finish_blocks]
    exact CombatState.finish_blocks_budget _ h.budget
  · rw [abstract_finish_blocks]
    exact CombatState.finish_blocks_clock _ (by simp [TwoDeck.abstract, TwoDeck.phase, hp])
      (by simp [TwoDeck.abstract, point]) h.clock
  · exact SpellResourceAllocation.seats_eq _ _ h.resources rfl

end CombatInvariant
