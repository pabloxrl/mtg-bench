import CombatSnapshot
import AdvancedAdvance
import AdvancedBegin
import SpellCombatResource

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedGameDomain
open CombatInvariant AdvancedResolve

theorem potential_attack {decks g} (h : Inv decks g) (id : U8) :
    AdvancedBudget.potential g g.active id = CombatPending.attackPower g id := by
  have d := CombatSnapshot.domain h
  unfold AdvancedBudget.potential SpellCombatLookupBudget.potential CombatPending.attackPower
  change (((CombatPending.board g).find? (fun p => p.id == id)).map AdvancedBudget.effectivePower).getD 0 = _
  cases found : (CombatPending.board g).find? (fun p => p.id == id) with
  | none => rfl
  | some p =>
    have member := List.mem_of_find?_eq_some found
    simp [AdvancedBudget.effectivePower,TwoDeck.combatPower,TwoDeck.permanent,
      d.physical g.active p member,d.counters g.active p member]

theorem basic {decks g} (h : Inv decks g) : AdvancedAccumulate.Domain g := by
  have d := CombatSnapshot.domain h
  exact d.basic

theorem attackers_distinct {decks g} (h : Inv decks g) :
    (g.combat.val.map Combat.attacker).Nodup := by
  have valid := h.valid
  rcases valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_⟩
  apply List.Nodup.of_map (fun id : U8 => id.val)
  simpa [TwoDeck.abstract,TwoDeck.combat,List.map_map,Function.comp_def] using hn

theorem blockers_distinct {decks g} (h : Inv decks g) :
    (AdvancedBudget.blockerIds g g.combat.length).Nodup := by
  have valid := h.valid
  rcases valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_⟩
  apply List.Nodup.of_map (fun id : U8 => id.val)
  simpa [AdvancedBudget.blockerIds,TwoDeck.abstract,TwoDeck.combat,List.map_map,
    List.map_flatMap,List.flatMap_map,Function.comp_def] using hn

/-- Distinct attacking objects are bounded by the physical nonland inventory. -/
theorem combat_inventory_bound {decks g} (h : Inv decks g) : g.combat.length ≤ 24 := by
  classical
  let ps := (seatAt g g.active).board.val
  have count := SpellResource.board_nonlands _ g (SpellInventoryBridge.conserved h.valid) g.active
  have hn := (attackers_distinct h).map (fun a b same => by scalar_tac :
    Function.Injective (fun id : U8 => id.val))
  have sub : (g.combat.val.map (fun c => c.attacker.val)) ⊆
      (ps.filter (fun p => decide (¬TwoDeck.land p.card.val))).map (fun p => p.id.val) := by
    intro id member
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
    obtain ⟨a,ha,hid,nonland,_⟩ := (CombatState.entries h.valid (TwoDeck.combat c)
      (List.mem_map.mpr ⟨c,hc,rfl⟩)).1
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simpa [TwoDeck.permanent] using nonland⟩,hid⟩
  have bound := hn.length_le_of_subset (by simpa only [List.map_map,Function.comp_def] using sub)
  have length_eq : ∀ xs : List Permanent,
      (xs.filter (fun p => decide (¬TwoDeck.land p.card.val))).length =
        (xs.map (fun p => SpellResource.nonland p.card)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons p ps ih =>
      have credit : SpellResource.nonland p.card = if TwoDeck.land p.card.val then 0 else 1 := by
        unfold SpellResource.nonland TwoDeck.land
        split_ifs <;> rfl
      simp only [decide_not] at ih
      by_cases land : TwoDeck.land p.card.val <;>
        simp [List.filter_cons,land,ih,credit,Nat.add_comm]
  simp only [List.length_map] at bound
  rw [length_eq] at bound
  change (ps.map (fun p => SpellResource.nonland p.card)).sum ≤ 24 at count
  change g.combat.val.length ≤ 24
  omega

theorem resolution {decks g} (h : Inv decks g) : AdvancedResolve.Domain g := by
  have d := CombatSnapshot.domain h
  refine ⟨basic h, ?_, d.graves, ?_, d.marked_bound, combat_inventory_bound h, ?_,
    attackers_distinct h, blockers_distinct h,
    SpellCombatResource.power_sum _ g (SpellInventoryBridge.conserved h.valid) h.resources, ?_⟩
  · intro player p hp
    have bounds := d.effective_toughness player p hp
    have base := SpellRegistry.base_toughness p.card (d.cards player p hp)
    omega
  · intro p
    exact (h.valid.1 (TwoDeck.player p)).2.1
  · intro c hc
    have hb := d.references c hc
    have ha := (d.assignments c hc).2
    refine ⟨hb.2.1,hb.1,by omega,?_⟩
    exact CombatSnapshot.assigned_point d c hc
  · intro c hc
    refine ⟨(d.references c hc).1,?_⟩
    obtain ⟨p,hp,hid,_,assigned⟩ := d.attackers c hc
    have potential : AdvancedBudget.potential g g.active c.attacker =
        TwoDeck.combatPower (TwoDeck.permanent p) := by
      unfold AdvancedBudget.potential SpellCombatLookupBudget.potential
      change (((CombatPending.board g).find? (fun q => q.id == c.attacker)).map AdvancedBudget.effectivePower).getD 0 = _
      cases found : (CombatPending.board g).find? (fun q => q.id == c.attacker) with
      | none =>
        have absent := List.find?_eq_none.mp found p hp
        simp [hid] at absent
      | some q =>
        have member := List.mem_of_find?_eq_some found
        have matching : q.id = p.id := by simpa [hid] using List.find?_some found
        have equal := d.unique q member p hp matching
        subst q
        simp [found,AdvancedBudget.effectivePower,TwoDeck.combatPower,TwoDeck.permanent,
          d.physical g.active p hp,d.counters g.active p hp]
    rw [potential]
    exact assigned

theorem capacity {decks g} (h : Inv decks g) (p : Player) :
    (seatAt g p).graveyard.length + (seatAt g p).board.length ≤ 40 := by
  have hc := (h.valid.1 (TwoDeck.player p)).1.length_eq
  simp only [TwoDeck.allCards,TwoDeck.abstract,TwoDeck.seat,List.length_append,
    List.length_map,DeploymentState.deck_length] at hc
  change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).graveyard.val.length +
    (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.val.length ≤ 40
  omega

theorem blockers_bound {decks s} (h : TwoDeck.Valid decks s) :
    (s.combat.flatMap TwoDeck.Combat.blockers).length ≤ (s.seats (TwoDeck.other s.active)).board.length := by
  have hn : (s.combat.flatMap TwoDeck.Combat.blockers).Nodup := by
    rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_⟩
    exact hn
  have hs : s.combat.flatMap TwoDeck.Combat.blockers ⊆
      (s.seats (TwoDeck.other s.active)).board.map TwoDeck.Permanent.id := by
    intro id hm
    obtain ⟨c,hc,hi⟩ := List.mem_flatMap.mp hm
    obtain ⟨p,hp,hid,_,_⟩ := (CombatState.entries h c hc).2.2.2.1 id hi
    exact List.mem_map.mpr ⟨p,hp,hid⟩
  simpa only [List.length_map] using hn.length_le_of_subset hs

theorem blockers_count {decks g} (h : Inv decks g) :
    AdvancedBudget.blockersCount g g.combat.length ≤ 40 := by
  have hb := blockers_bound h.valid
  have hl := (h.valid.1 (TwoDeck.other (TwoDeck.player g.active))).2.2.2.2.2.1
  simp only [TwoDeck.abstract,TwoDeck.seat,List.length_map, List.flatMap_map,
    TwoDeck.combat,List.length_flatMap,Function.comp_def] at hb hl
  unfold AdvancedBudget.blockersCount
  rw [List.take_length]
  change (g.combat.val.map (fun c => c.blockers.val.length)).sum ≤ 40
  omega

def allBoard (g : Game) := (seatAt g .One).board.val ++ (seatAt g .Two).board.val

theorem all_mem (g : Game) (player : Player) (p : Permanent)
    (hp : p ∈ (seatAt g player).board.val) : p ∈ allBoard g := by
  cases player
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ hp

theorem unique {decks g} (h : Inv decks g)
    (player other : Player) (p q : Permanent)
    (hp : p ∈ (seatAt g player).board.val) (hq : q ∈ (seatAt g other).board.val)
    (hid : p.id.val = q.id.val) : p = q := by
  have hn : ((allBoard g).map (fun p => p.id.val)).Nodup := by
    simpa [TwoDeck.boardIds,TwoDeck.abstract,TwoDeck.seat,TwoDeck.permanent,
      allBoard,seatAt,TwoDeck.player,TwoDeck.atPlayer,List.map_append,List.map_map,Function.comp_def] using h.valid.2.1
  exact List.inj_on_of_nodup_map hn (all_mem g player p hp) (all_mem g other q hq) hid

theorem lands_outside {decks g} (h : Inv decks g)
    (player : Player) (p : Permanent) (hp : p ∈ (seatAt g player).board.val)
    (hl : TwoDeck.land p.card.val) : AdvancedNoncombat.Outside g p.id := by
  intro c hc
  have he := CombatState.entries h.valid (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  obtain ⟨⟨a,ha,hid,hnland,_,_,_⟩,_,_,hblocks,_,_⟩ := he
  have ha' : a ∈ (seatAt g g.active).board.val.map TwoDeck.permanent := ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
  constructor
  · intro heq
    have he : p = q := unique h player g.active p q hp hq (by
      change q.id.val = c.attacker.val at hid
      rw [heq] at hid
      exact hid.symm)
    exact hnland (he ▸ hl)
  · intro hm
    obtain ⟨b,hb,hbid,hbland,_⟩ := hblocks p.id.val (List.mem_map.mpr ⟨p.id,hm,rfl⟩)
    have hother : TwoDeck.other (TwoDeck.player g.active) = TwoDeck.player (Foundation.other g.active) := by cases g.active <;> rfl
    have hb' : b ∈ (seatAt g (Foundation.other g.active)).board.val.map TwoDeck.permanent := by
      simpa only [TwoDeck.abstract,hother,TwoDeck.seat,seatAt] using hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb'
    have he : p = r := unique h player (Foundation.other g.active) p r hp hr hbid.symm
    exact hbland (he ▸ hl)

theorem domain {decks g} (h : Inv decks g) (hp : g.phase = .Damage) (point : g.priority_point = none) : AdvancedAdvance.Domain g := by
  have hc := (AdvancedClock.abstract_clock g).mp h.clock
  refine ⟨resolution h, AdvancedClock.window_decision g point hc.1, ?_, ?_, hp, hc.2, capacity h, ?_, ?_, blockers_count h, ?_⟩
  · exact h.valid.2.2.2.2.1
  · exact h.valid.2.2.2.2.2.1
  · intro player p hp
    have bounds := (CombatSnapshot.domain h).effective_toughness player p hp
    omega
  · exact lands_outside h
  · intro c hm
    exact (CombatPending.assignment_bound h c hm).2

/-- Safety conditions for actual one-step execution with response windows follow from the initialized
    game invariant; callers do not supply a separate ledger or second-step domain. -/
@[step] theorem advance {decks g} (h : Inv decks g) (hp : g.phase = .Damage) (point : g.priority_point = none) :
    Game.advance_damage g ⦃ r => AdvancedAdvance.Transition g r ∧ InteractionCombatClock.Valid r ⦄ :=
  AdvancedAdvance.advance g (domain h hp point)

abbrev prepare (g : Game) : Game := {g with phase := .Damage, actor := g.active}

theorem started_domain {decks g r} (h : Inv decks g) (hp : g.phase = .Block) (point : g.priority_point = none)
    (hr : r = {prepare g with early_participants := r.early_participants, first_damage_step := !r.early_participants.val.isEmpty}) : AdvancedAdvance.Domain r := by
  have hd := resolution h
  have hc := (AdvancedClock.abstract_clock g).mp h.clock
  rw [hr]
  refine ⟨⟨⟨hd.boards,hd.unique,hd.cards,hd.powerBudget,hd.ids,hd.physical,hd.counters⟩,hd.toughnessBudget,
    hd.graves,hd.life,hd.marked_bound,hd.combat_bound,hd.entries,
    hd.attackers,hd.blockers,hd.powers,hd.assignedPower⟩,?_,
    h.valid.2.2.2.2.1,h.valid.2.2.2.2.2.1,rfl,?_,
    capacity (g := g) h,?_,lands_outside (g := g) h,blockers_count (g := g) h,?_⟩
  · intro p
    have hl := AdvancedClock.window_decision g point hc.1 p
    simp only [AdvancedClock.ceiling,AdvancedClock.allowance,hp] at hl
    change (seatAt g p).life.val ≤ _
    simp only [AdvancedClock.ceiling,prepare,AdvancedClock.allowance]
    cases he : r.early_participants.val <;> simpa [he] using hl
  · cases he : r.early_participants.val <;> simp [he]
  · intro player p hp
    have bounds := (CombatSnapshot.domain h).effective_toughness player p hp
    omega
  · intro c hm
    exact (CombatPending.assignment_bound h c hm).2

/-- The actual first-step initializer establishes the complete safety domain for
    advancement from a preserved block-phase state. -/
@[step] theorem begin_checked {decks g} (h : Inv decks g) (hp : g.phase = .Block) (point : g.priority_point = none) :
    Game.begin_damage (prepare g) ⦃ r =>
      r.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly g) ∧
      r = {prepare g with early_participants := r.early_participants, first_damage_step := !r.early_participants.val.isEmpty} ∧
      AdvancedAdvance.Domain r ⦄ := by
  have hb := basic h
  have hd := resolution h
  apply WP.spec_mono (AdvancedBegin.begin_damage (prepare g) (by have bound := hd.combat_bound; change g.combat.length ≤ 40; omega)
    hb.boards hb.unique hb.cards (fun c hc => (hd.entries c hc).1))
  intro r hr
  exact ⟨hr.1,hr.2,started_domain h hp point hr.2⟩

end AdvancedGameDomain
