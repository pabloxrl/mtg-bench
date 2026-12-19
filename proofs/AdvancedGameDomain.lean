import CombatSnapshot
import AdvancedAdvance
import AdvancedBegin

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedGameDomain
open CombatInvariant AdvancedResolve

theorem basic {decks g} (h : Inv decks g) : AdvancedAccumulate.Domain g := by
  have d := CombatSnapshot.domain h
  exact ⟨d.boards,d.unique_boards,d.cards,d.ids⟩

theorem resolution {decks g} (h : Inv decks g) : AdvancedResolve.Domain g := by
  have d := CombatSnapshot.domain h
  refine ⟨basic h, d.graves, ?_, d.marked_bound, d.combat_bound, ?_⟩
  · intro p
    exact (h.valid.1 (TwoDeck.player p)).2.1
  · intro c hc
    have hb := d.references c hc
    have ha := (d.assignments c hc).2
    refine ⟨hb.2.1,hb.1,by omega,?_⟩
    exact CombatSnapshot.assigned_point d c hc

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
  refine ⟨resolution h, AdvancedClock.window_decision g point hc.1, ?_, ?_, hp, hc.2, capacity h, ?_, blockers_count h, ?_⟩
  · exact h.valid.2.2.2.2.1
  · exact h.valid.2.2.2.2.2.1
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
  refine ⟨⟨⟨hd.boards,hd.unique,hd.cards,hd.ids⟩,hd.graves,hd.life,hd.marked_bound,
    hd.combat_bound,hd.entries⟩,?_,h.valid.2.2.2.2.1,h.valid.2.2.2.2.2.1,rfl,?_,
    capacity (g := g) h,lands_outside (g := g) h,blockers_count (g := g) h,?_⟩
  · intro p
    have hl := AdvancedClock.window_decision g point hc.1 p
    simp only [AdvancedClock.ceiling,AdvancedClock.allowance,hp] at hl
    change (seatAt g p).life.val ≤ _
    simp only [AdvancedClock.ceiling,prepare,AdvancedClock.allowance]
    cases he : r.early_participants.val <;> simpa [he] using hl
  · cases he : r.early_participants.val <;> simp [he]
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
  apply WP.spec_mono (AdvancedBegin.begin_damage (prepare g) hd.combat_bound
    hb.boards hb.unique hb.cards (fun c hc => (hd.entries c hc).1))
  intro r hr
  exact ⟨hr.1,hr.2,started_domain h hp point hr.2⟩

end AdvancedGameDomain
