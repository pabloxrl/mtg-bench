import ActivatedAttack
import ActivatedCombatDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedBlock
open OpeningTransition DeploymentAPI ActivatedCombatMembership

theorem block_domain (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (combat : Valid g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none) : CombatAPI.BlockDomain g := by
  have boards := ActivatedAttack.board_bound decks g domain.state.core.structural.inventory
  have cards := ActivatedAttack.board_cards decks g domain.state.core.structural.inventory domain.state.core.structural.legacy
  refine ⟨⟨boards g.active,cards g.active,?_,?_⟩,point,phase,live,boards g.actor,cards g.actor,
    domain.state.geometry.combat,?_,domain.state.core.structural.triggers_empty⟩
  · exact InteractionIdentity.board_unique g domain.state.core.structural.identities g.active
  · intro c hc
    obtain ⟨p,hp,id,_⟩ := combat.attackerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    exact ⟨p,hp,UScalar.eq_of_val_eq id⟩
  · intro c hc
    have bound := domain.state.geometry.blockers c hc
    have length := combat.lengths (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    simp only [TwoDeck.combat,List.length_map] at length
    exact ⟨bound,by change c.assigned.val.length ≤ 40; change c.blockers.val.length ≤ 40 at bound; omega⟩

theorem entry_sublist (cs : List TwoDeck.Combat) (c : TwoDeck.Combat) (member : c ∈ cs) :
    c.blockers.Sublist (cs.flatMap TwoDeck.Combat.blockers) := by
  induction cs with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | old
    · exact List.sublist_append_left _ _
    · exact (ih old).trans (List.sublist_append_right _ _)

theorem entry_bound (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (combat : Valid g)
    (c : Combat) (member : c ∈ g.combat.val) : c.blockers.length ≤ 24 := by
  have sub := entry_sublist (g.combat.val.map TwoDeck.combat) (TwoDeck.combat c) (List.mem_map.mpr ⟨c,member,rfl⟩)
  have cap := ActivatedCombatCapacity.blockers decks g inventory combat
  have length := sub.length_le
  simp only [TwoDeck.combat,List.length_map] at length
  change c.blockers.val.length ≤ 24
  omega

@[step] theorem applies (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (combat : Valid g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (blocker attacker : U8) (member : Action.Block blocker attacker ∈ CombatAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ ActivatedTurnDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.block g (block_domain decks g domain combat live phase point) blocker attacker member)
  rintro r ⟨ok,index,c,blockers,assigned,cs,hi,selected,hid,hblocks,hassigned,hcs,state⟩
  have here := List.mem_of_getElem? selected
  have cap := entry_bound decks g domain.state.core.structural.inventory combat c here
  have geometry : ActivatedGeometry.Bounded {g with combat := cs} := by
    constructor
    · have old := domain.state.geometry.combat
      simpa only [alloc.vec.Vec.length,hcs,List.length_set] using old
    · intro entry member
      change entry ∈ cs.val at member
      rw [hcs] at member
      rcases List.mem_or_eq_of_mem_set member with old | new
      · exact domain.state.geometry.blockers entry old
      · rw [new]
        change blockers.val.length ≤ 40
        rw [hblocks,List.length_append,List.length_singleton]
        change c.blockers.val.length ≤ 24 at cap
        omega
  rw [state]
  exact ⟨ok,⟨⟨⟨domain.state.core.structural.inventory,
    ⟨domain.state.core.structural.identities.below,domain.state.core.structural.identities.unique⟩,
    domain.state.core.structural.allocation,domain.state.core.structural.payload,
    ⟨domain.state.core.structural.protocol.active,domain.state.core.structural.protocol.owner⟩,domain.state.core.structural.triggers_empty,domain.state.core.structural.legacy⟩,
    domain.state.core.bounds,domain.state.core.potential,
    ⟨domain.state.core.resource.nonnegative,domain.state.core.resource.power,domain.state.core.resource.toughness⟩,domain.state.core.plain⟩,geometry⟩,
    domain.clock⟩

theorem updated (g : Game) (combat : Valid g) (index : Usize) (c : Combat)
    (selected : g.combat.val[index.val]? = some c) (blocker : U8)
    (fresh : blocker.val ∉ (g.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers)
    (reference : Reference g (Foundation.other g.active) blocker.val)
    (blockers : alloc.vec.Vec U8) (assigned : alloc.vec.Vec U16) (cs : alloc.vec.Vec Combat)
    (hblocks : blockers.val = c.blockers.val ++ [blocker])
    (hassigned : assigned.val = c.assigned.val ++ [0#u16])
    (shape : cs.val = g.combat.val.set index.val {c with blockers,assigned,blocked := true}) :
    Valid {g with combat := cs} := by
  obtain ⟨hi,hc⟩ := List.getElem?_eq_some_iff.mp selected
  have mapped : cs.val.map TwoDeck.combat = (g.combat.val.map TwoDeck.combat).set index.val
      (CombatState.addBlock (TwoDeck.combat c) blocker.val) := by
    simp [shape,List.map_set,CombatState.addBlock,TwoDeck.combat,hblocks,hassigned]
  have here : TwoDeck.combat c ∈ g.combat.val.map TwoDeck.combat :=
    List.mem_map.mpr ⟨c,List.mem_of_getElem? selected,rfl⟩
  have lookup : (g.combat.val.map TwoDeck.combat)[index.val]'(by simpa using hi) = TwoDeck.combat c := by simp [hc]
  have attackers : (cs.val.map TwoDeck.combat).map TwoDeck.Combat.attacker =
      (g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker := by
    rw [mapped,List.map_set]
    have value : ((g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker)[index.val]'(by simpa using hi) = (TwoDeck.combat c).attacker := by simp [hc]
    change ((g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker).set index.val (TwoDeck.combat c).attacker = _
    rw [← value]
    exact List.set_getElem_self _
  have flat : ((cs.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers).Perm
      ((g.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers ++ [blocker.val]) := by
    rw [mapped]
    apply CombatState.flatMap_set_append_perm _ TwoDeck.Combat.blockers index.val _ blocker.val (by simpa using hi)
    simp [CombatState.addBlock,lookup]
  constructor
  · change ((cs.val.map TwoDeck.combat).map TwoDeck.Combat.attacker).Nodup
    rw [attackers]
    exact combat.attackers
  · intro entry member
    change entry ∈ cs.val.map TwoDeck.combat at member
    rw [mapped] at member
    rcases List.mem_or_eq_of_mem_set member with old | new
    · exact combat.attackerRefs entry old
    · rw [new]
      exact combat.attackerRefs (TwoDeck.combat c) here
  · apply flat.nodup_iff.mpr
    apply List.nodup_append.mpr
    refine ⟨combat.blockers,by simp,?_⟩
    intro x hx y hy eq
    have same := List.mem_singleton.mp hy
    apply fresh
    simpa only [eq.trans same] using hx
  · intro entry member id hid
    change entry ∈ cs.val.map TwoDeck.combat at member
    rw [mapped] at member
    rcases List.mem_or_eq_of_mem_set member with old | new
    · exact combat.blockerRefs entry old id hid
    · rw [new] at hid
      rcases List.mem_append.mp hid with old | new
      · exact combat.blockerRefs (TwoDeck.combat c) here id old
      · have eq := List.mem_singleton.mp new
        rw [eq]
        exact reference
  · intro entry member
    change entry ∈ cs.val.map TwoDeck.combat at member
    rw [mapped] at member
    rcases List.mem_or_eq_of_mem_set member with old | new
    · exact combat.lengths entry old
    · rw [new]
      simpa only [CombatState.addBlock,List.length_append,List.length_singleton] using
        congrArg (fun n => n+1) (combat.lengths (TwoDeck.combat c) here)
  · intro entry member nonempty
    change entry ∈ cs.val.map TwoDeck.combat at member
    rw [mapped] at member
    rcases List.mem_or_eq_of_mem_set member with old | new
    · exact combat.history entry old nonempty
    · rw [new]; rfl

@[step] theorem membership (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (combat : Valid g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (actor : g.actor = Foundation.other g.active) (blocker attacker : U8)
    (member : Action.Block blocker attacker ∈ CombatAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have eligible : Action.Block blocker attacker ∈ CombatMenus.blocks
      (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (seat g).board.val := by
    simpa [CombatAPI.blockMenu] using member
  obtain ⟨⟨p,hp,pid,nonland,_,_⟩,unused,_⟩ := (CombatMenus.block_mem _ _ _ _ _).mp eligible
  have physical : p.token = none := by
    cases act : g.actor <;> simp [seat,OpeningRound.get,actorFin,act] at hp
    · exact domain.state.core.plain.1 0 p hp
    · exact domain.state.core.plain.1 1 p hp
  have nonland : ¬TwoDeck.land p.card.val := by simpa [physical,TwoDeck.land] using nonland
  have reference : Reference g (Foundation.other g.active) blocker.val := by
    refine ⟨p,?_,by rw [pid],nonland⟩
    simpa only [AdvancedSurvivors.board,← actor,DeploymentAPI.seat_at] using hp
  have fresh : blocker.val ∉ (g.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers := by
    intro member
    obtain ⟨c,hc,hid⟩ := List.mem_flatMap.mp member
    obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hc
    obtain ⟨id,member,equal⟩ := List.mem_map.mp hid
    have same : id = blocker := UScalar.eq_of_val_eq equal
    exact unused old hold (same ▸ member)
  apply WP.spec_mono (CombatAPI.block g (block_domain decks g domain combat live phase point) blocker attacker member)
  rintro r ⟨ok,index,c,blockers,assigned,cs,hi,selected,hid,hblocks,hassigned,hcs,state⟩
  rw [state]
  exact ⟨ok,updated g combat index c selected blocker fresh reference blockers assigned cs hblocks hassigned hcs⟩

#print axioms block_domain
#print axioms entry_bound
#print axioms applies
#print axioms updated
#print axioms membership
end ActivatedBlock
