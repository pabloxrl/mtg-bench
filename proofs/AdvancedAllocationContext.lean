import AdvancedAllocationMatrix

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationContext
open AdvancedAllocationDomain CombatAllocation

structure Context (decks : TwoDeck.Player → cards.Deck) (base initial : Game) : Prop where
  domain : AdvancedAdvance.Domain initial
  data : AdvancedCombatData.Data decks base initial
  basis : Basis base initial
  alive : ∀ p, 0 < (AdvancedResolve.seatAt initial p).life.val
  entries : ∀ c ∈ (TwoDeck.abstract initial).combat, CombatState.Entry (TwoDeck.abstract initial) c
  attackers : ((TwoDeck.abstract initial).combat.map TwoDeck.Combat.attacker).Nodup
  blockers : ((TwoDeck.abstract initial).combat.flatMap TwoDeck.Combat.blockers).Nodup

/-- The allocated, pre-damage state is not a public decision boundary when all
    points are assigned. Its needed composition conditions are derived here. -/
theorem allocation {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none) (ho : g.outcome = none) (i : Usize) (c : Combat)
    (hc : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16)
    (hlen : xs.length = c.assigned.length)
    (hsum : face.val + total xs.val ≤ CombatPending.attackPower g c.attacker) :
    Context decks g (allocate g i c xs face) := by
  have hcm := List.mem_of_getElem? hc
  have hd := AdvancedGameDomain.domain h hp point
  obtain ⟨p,hpm,hid,hcard,_⟩ := CombatPending.attacker h c hcm
  have hpower : CombatPending.attackPower g c.attacker = TwoDeck.combatPower (TwoDeck.permanent p) := by
    rw [← hid,CombatPending.power_lookup h p hpm]
  have temp := DeploymentInvariant.temporary_at h g.active p hpm
  have base := (CombatPending.power_facts p.card hcard).2
  have bound : TwoDeck.combatPower (TwoDeck.permanent p) ≤ 23 := by
    simp [TwoDeck.combatPower,TwoDeck.permanent,hd.physical g.active p hpm,hd.counters g.active p hpm]
    simp only [SpellTemporaryBounds.Stats] at temp
    omega
  have hmax : face.val + total xs.val ≤ 23 := hsum.trans (by rw [hpower]; exact bound)
  have hdomain := AdvancedAllocationDomain.domain hd i c hc xs face hlen hmax (by rw [AdvancedGameDomain.potential_attack h]; exact hsum)
  have hab := AdvancedAllocationInvariant.abstract_allocate g i c xs face
  have hcp : (TwoDeck.abstract g).combat[i.val]? = some (TwoDeck.combat c) := by
    simp [TwoDeck.abstract,List.getElem?_map,hc]
  have hlenp : (xs.val.map UScalar.val).length = (TwoDeck.combat c).blockers.length := by
    have hb := (hd.entries c hcm).2.1
    simp only [TwoDeck.combat,List.length_map]
    change xs.val.length = c.assigned.val.length at hlen
    change c.assigned.val.length = c.blockers.val.length at hb
    omega
  have hpure : ∀ a ∈ ((TwoDeck.abstract g).seats (TwoDeck.abstract g).active).board,
      a.id = (TwoDeck.combat c).attacker → face.val + (xs.val.map UScalar.val).sum ≤ TwoDeck.combatPower a := by
    intro a ha hai
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp ha
    have hrawid : raw.id = c.attacker := by
      change raw.id.val = c.attacker.val at hai
      scalar_tac
    have he := CombatPending.power_lookup h raw hraw
    rw [hrawid] at he
    change face.val + (xs.val.map UScalar.val).sum ≤ TwoDeck.combatPower (TwoDeck.permanent raw)
    rw [← he]
    exact hsum
  have he := AdvancedAllocationState.entries h.valid (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
    i.val (TwoDeck.combat c) hcp (xs.val.map UScalar.val) face.val hlenp hpure
  have hna : ((TwoDeck.abstract g).combat.map TwoDeck.Combat.attacker).Nodup := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha,_⟩
    exact ha
  have hnb : ((TwoDeck.abstract g).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩
    exact hb
  have hdata := AdvancedCombatData.combat (AdvancedCombatData.current h hp point)
    (g.combat.set i {c with assigned := xs,assigned_player := face})
  refine ⟨hdomain,hdata,allocation_basis g i c hc xs face,AdvancedStart.alive (g := g) h ho,?_,?_,?_⟩
  · rw [hab]; exact he
  · rw [hab,AdvancedAllocationState.attackers _ _ _ hcp]; exact hna
  · rw [hab,AdvancedAllocationState.blockers _ _ _ hcp]; exact hnb

structure MatrixDomain (g : Game) : Prop extends CombatPending.Domain g where
  attackers_unique : (g.combat.val.map Combat.attacker).Nodup
  blockers_unique : ∀ c ∈ g.combat.val, c.blockers.val.Nodup
  lengths : ∀ c ∈ g.combat.val, c.assigned.val.length = c.blockers.val.length

theorem matrix_domain {g} (hd : AdvancedResolve.Domain g)
    (he : ∀ c ∈ (TwoDeck.abstract g).combat, CombatState.Entry (TwoDeck.abstract g) c)
    (ha : ((TwoDeck.abstract g).combat.map TwoDeck.Combat.attacker).Nodup)
    (hb : ((TwoDeck.abstract g).combat.flatMap TwoDeck.Combat.blockers).Nodup) : MatrixDomain g := by
  have hatt : ∀ c ∈ g.combat.val, ∃ p ∈ CombatPending.board g,
      p.id = c.attacker ∧ p.card.val < 52 ∧
      c.assigned_player.val + total c.assigned.val ≤ TwoDeck.combatPower (TwoDeck.permanent p) := by
    intro c hc
    have hentry := he (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    obtain ⟨a,ham,hai,_,_,_,hs⟩ := hentry.1
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ham
    have hid : p.id = c.attacker := by
      change p.id.val = c.attacker.val at hai
      scalar_tac
    exact ⟨p,hp,hid,hd.cards _ p hp,hs⟩
  refine ⟨⟨by have := hd.combat_bound; omega,hd.boards g.active,hd.cards g.active,?_,hd.unique g.active,hatt,?_⟩,?_,?_,?_⟩
  · intro p hp
    have facts := CombatPending.power_facts p.card (hd.cards _ p hp)
    have base := facts.2
    rw [← facts.1] at base
    have budget := hd.powerBudget _ p hp
    exact LegacyCharacteristics.power p (hd.physical g.active p hp) (hd.counters g.active p hp) (by omega) ⟨budget.1,by omega⟩
  · intro c hc
    obtain ⟨p,hp,_,hcard,hs⟩ := hatt c hc
    have budget := hd.powerBudget _ p hp
    have facts := (CombatPending.power_facts p.card hcard).1
    have hpower : TwoDeck.combatPower (TwoDeck.permanent p) ≤ 23 := by
      simp [TwoDeck.combatPower,TwoDeck.permanent,hd.physical g.active p hp,hd.counters g.active p hp]
      rw [facts] at budget
      omega
    have hentry := hd.entries c hc
    exact ⟨by rw [hentry.2.1]; exact hentry.1,by omega⟩
  · apply List.Nodup.of_map UScalar.val
    simpa [TwoDeck.abstract,TwoDeck.combat,List.map_map,Function.comp_def] using ha
  · intro c hc
    have hm : TwoDeck.combat c ∈ (TwoDeck.abstract g).combat := List.mem_map.mpr ⟨c,hc,rfl⟩
    have hn := (List.nodup_flatMap.mp hb).1 (TwoDeck.combat c) hm
    exact List.Nodup.of_map UScalar.val hn
  · intro c hc
    exact (hd.entries c hc).2.1

theorem Context.matrix {decks base initial} (h : Context decks base initial) : MatrixDomain initial :=
  matrix_domain h.domain.toResolve h.entries h.attackers h.blockers

theorem second_matrix {decks base g} (h : AdvancedEarly.Second decks base g) : MatrixDomain g :=
  matrix_domain h.domain h.entries h.attackers h.blockers

theorem MatrixDomain.target {g} (h : MatrixDomain g) :
    ∃ t : AdvancedAllocationTargets.Target, AdvancedAllocationTargets.Full g t :=
  AdvancedAllocationMatrix.target_exists g h.attackers_unique h.blockers_unique h.lengths

/-- The current shared-definition invariant supplies the matrix conditions,
    including combat membership after a blocker pays a tap cost. -/
theorem current {decks g} (h : ActivatedGlobal.Live decks g) (ho : g.outcome = none) : MatrixDomain g := by
  have combat := h.state.live.combat.combat
  refine ⟨ActivatedPendingDomain.pending (ActivatedGlobal.playerDecks decks) g h.state ho h.allocations,?_,?_,?_⟩
  · apply List.Nodup.of_map UScalar.val
    simpa [TwoDeck.combat,List.map_map,Function.comp_def] using combat.attackers
  · intro c hc
    have hn := (List.nodup_flatMap.mp combat.blockers).1 (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    exact List.Nodup.of_map UScalar.val hn
  · intro c hc
    simpa [TwoDeck.combat] using combat.lengths (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)

theorem allocated_matrix {decks g} (h : ActivatedGlobal.Live decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none) (ho : g.outcome = none)
    (i : Usize) (c : Combat) (hc : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (hlen : xs.length = c.assigned.length)
    (hsum : face.val + total xs.val ≤ CombatPending.attackPower g c.attacker) :
    MatrixDomain (allocate g i c xs face) :=
  current (ActivatedGlobalDamage.allocated decks g h ho hp point i c hc xs face hlen hsum) ho

#print axioms allocated_matrix
end AdvancedAllocationContext
