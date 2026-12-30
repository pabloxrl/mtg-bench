import SharedCombatContinuity
import SharedAttackCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatDeclarations
open AdvancedSurvivors OpeningTransition DeploymentAPI

theorem reference_extended (g r : Game) (player : Player) (id : Nat)
    (objects : ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SharedCombatContinuity.key).Sublist
      (r.seats.val[i.val].board.val.map SharedCombatContinuity.key))
    (before : SharedCombatMembership.Reference g player id) : SharedCombatMembership.Reference r player id := by
  obtain ⟨p,hp,hid,nonland⟩ := before
  have extension : ((board g player).val.map SharedCombatContinuity.key).Sublist ((board r player).val.map SharedCombatContinuity.key) := by
    cases player
    · exact objects 0
    · exact objects 1
  obtain ⟨q,hq,key⟩ := List.mem_map.mp (extension.subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have ids := congrArg Prod.fst key
  have cards := congrArg Prod.snd key
  simp only [SharedCombatContinuity.key] at ids cards
  exact ⟨q,hq,ids.trans hid,by simpa only [cards] using nonland⟩

theorem appended (g r : Game) (combat : SharedCombatMembership.Valid g)
    (objects : ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SharedCombatContinuity.key).Sublist
      (r.seats.val[i.val].board.val.map SharedCombatContinuity.key))
    (active : r.active = g.active) (id : U8)
    (fresh : id.val ∉ ((g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker))
    (reference : SharedCombatMembership.Reference r r.active id.val)
    (shape : r.combat.val = g.combat.val ++ [CombatAPI.newCombat id]) :
    SharedCombatMembership.Valid r := by
  have mapped : r.combat.val.map TwoDeck.combat = g.combat.val.map TwoDeck.combat ++
      [TwoDeck.combat (CombatAPI.newCombat id)] := by rw [shape]; simp
  constructor
  · simp only [mapped,List.map_append,List.map_cons,List.map_nil]
    apply List.nodup_append.mpr
    refine ⟨combat.attackers,by simp,?_⟩
    intro x hx y hy eq
    have same := List.mem_singleton.mp hy
    apply fresh
    simpa only [eq.trans same,CombatAPI.newCombat,TwoDeck.combat] using hx
  · intro c member
    rw [mapped] at member
    rcases List.mem_append.mp member with old | new
    · rw [active]
      exact reference_extended g r g.active c.attacker objects (combat.attackerRefs c old)
    · have eq := List.mem_singleton.mp new
      rw [eq]
      exact reference
  · simpa [mapped,CombatAPI.newCombat,TwoDeck.combat,alloc.vec.Vec.new] using combat.blockers
  · intro c member bid hbid
    rw [mapped] at member
    rcases List.mem_append.mp member with old | new
    · rw [active]
      exact reference_extended g r (Foundation.other g.active) bid objects (combat.blockerRefs c old bid hbid)
    · have eq := List.mem_singleton.mp new
      simp [eq,CombatAPI.newCombat,TwoDeck.combat,alloc.vec.Vec.new] at hbid
  · intro c member
    rw [mapped] at member
    rcases List.mem_append.mp member with old | new
    · exact combat.lengths c old
    · have eq := List.mem_singleton.mp new
      simp [eq,CombatAPI.newCombat,TwoDeck.combat,alloc.vec.Vec.new]
  · intro c member nonempty
    rw [mapped] at member
    rcases List.mem_append.mp member with old | new
    · exact combat.history c old nonempty
    · have eq := List.mem_singleton.mp new
      simp [eq,CombatAPI.newCombat,TwoDeck.combat,alloc.vec.Vec.new] at nonempty


@[step] theorem membership (g : Game)
    (ready : SharedAttackAPI.AttackDomain g) (combat : SharedCombatMembership.Valid g)
    (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (actor : g.actor = g.active) (id : U8) (member : Action.Attack id ∈ SharedAttackAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ SharedCombatMembership.Valid r.2 ⦄ := by
  have eligible : Action.Attack id ∈ CombatMenus.attacks g.combat.val (seat g).board.val := by
    simpa [SharedAttackAPI.attackMenu] using member
  obtain ⟨q,hq,qid,nonland,untapped,sick,fresh⟩ := (CombatMenus.attack_mem _ _ _).mp eligible
  have nonland : SharedStable.land q = false := by
    cases token : q.token <;> simp_all [SharedStable.land]
  have reference : SharedCombatMembership.Reference g g.active id.val := by
    refine ⟨q,?_,by rw [qid],nonland⟩
    simpa only [AdvancedSurvivors.board,← actor,DeploymentAPI.seat_at] using hq
  have freshId : id.val ∉ ((g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker) := by
    intro member
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp member
    obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hc
    have same : old.attacker = id := UScalar.eq_of_val_eq eq
    apply fresh
    exact List.mem_map.mpr ⟨old,hold,same.trans qid.symm⟩
  apply WP.spec_mono (SharedAttackAPI.attack g ready id ready.combat_bound member)
  rintro r ⟨ok,index,p,board,cs,hi,selected,hid,hboard,hcs,state⟩
  have keys := SharedTapBoard.mapped (seat g).board index p
    (!(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance) selected SharedCombatContinuity.key (by intros; rfl)
  have keysEq : board.val.map SharedCombatContinuity.key = (seat g).board.val.map SharedCombatContinuity.key := by
    simpa only [alloc.vec.Vec.set_val_eq,← hboard] using keys
  have forward : ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SharedCombatContinuity.key).Sublist
      (r.2.seats.val[i.val].board.val.map SharedCombatContinuity.key) := by
    rw [state]
    intro i
    fin_cases i <;> cases act : g.actor <;>
      simp [seat,OpeningRound.get,actorFin,actorIndex,act,Array.set_val_eq] at keysEq ⊢
    all_goals rw [keysEq]
  have active : r.2.active = g.active := by rw [state]
  have newReference := reference_extended g r.2 g.active id.val forward reference
  exact ⟨ok,appended g r.2 combat forward active id freshId (by simpa only [active] using newReference)
    (by simpa only [state,SharedAttackAPI.newCombat,CombatAPI.newCombat] using hcs)⟩


#print axioms membership
#print axioms reference_extended
#print axioms appended
end SharedCombatDeclarations
