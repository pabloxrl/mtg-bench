import ActivatedCombatCapacity
import ActivatedDeclarationFrame

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAttack
open OpeningTransition DeploymentAPI

 theorem board_bound (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (player : Player) :
    (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.length ≤ 40 := by
  have total := ActivatedInventory.seat_total decks g inventory player
  omega

theorem board_cards (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (legacy : LegacyRegistry.Decks decks) (player : Player) :
    ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val, p.card.val < 52 := by
  intro p hp
  apply ActivatedInventory.supported_legacy decks g inventory legacy player p.card
  simp only [ActivatedInventory.inventory,InteractionInventory.seatCards,List.mem_append]
  exact Or.inl (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))

theorem attack_domain (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = none) : CombatAPI.AttackDomain g :=
  ⟨domain.state.geometry.combat,point,phase,live,
    board_bound decks g domain.state.core.structural.inventory g.actor,
    board_cards decks g domain.state.core.structural.inventory domain.state.core.structural.legacy g.actor,
    domain.state.core.structural.triggers_empty⟩

@[step] theorem applies (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (combat : ActivatedCombatMembership.Valid g)
    (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (id : U8) (member : Action.Attack id ∈ CombatAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ ActivatedTurnDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.attack g (attack_domain decks g domain live phase point) id domain.state.geometry.combat member)
  rintro r ⟨ok,index,p,board,cs,hi,selected,hid,hboard,hcs,state⟩
  have cap := ActivatedCombatCapacity.attackers decks g domain.state.core.structural.inventory combat
  have geometry : cs.length ≤ 40 := by
    change cs.val.length ≤ 40
    rw [hcs,List.length_append,List.length_singleton]
    change g.combat.val.length ≤ 24 at cap
    omega
  have blockers : ∀ c ∈ cs.val, c.blockers.length ≤ 40 := by
    intro c hc
    rw [hcs] at hc
    rcases List.mem_append.mp hc with old | new
    · exact domain.state.geometry.blockers c old
    · have eq := List.mem_singleton.mp new
      rw [eq]
      simp [CombatAPI.newCombat,alloc.vec.Vec.new]
  have sameSeat : seat g = InteractionActivation.seat g := DeploymentAPI.activation_seat g
  have boardEq : board = (InteractionActivation.seat g).board.set index
      {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance} := by
    apply alloc.vec.Vec.ext
    simpa only [alloc.vec.Vec.set_val_eq,sameSeat] using hboard
  rw [sameSeat] at selected
  have output := ActivatedDeclarationFrame.tapped decks g domain live empty mana p index
    (!(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance)
    cs selected geometry blockers
  exact ⟨ok,by simpa only [state,boardEq,sameSeat] using output⟩

theorem appended (g r : Game) (combat : ActivatedCombatMembership.Valid g)
    (objects : ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SpellObjects.key).Sublist
      (r.seats.val[i.val].board.val.map SpellObjects.key))
    (active : r.active = g.active) (id : U8)
    (fresh : id.val ∉ ((g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker))
    (reference : ActivatedCombatMembership.Reference r r.active id.val)
    (shape : r.combat.val = g.combat.val ++ [CombatAPI.newCombat id]) :
    ActivatedCombatMembership.Valid r := by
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
      exact ActivatedCombatMembership.reference_extended g r g.active c.attacker objects (combat.attackerRefs c old)
    · have eq := List.mem_singleton.mp new
      rw [eq]
      exact reference
  · simpa [mapped,CombatAPI.newCombat,TwoDeck.combat,alloc.vec.Vec.new] using combat.blockers
  · intro c member bid hbid
    rw [mapped] at member
    rcases List.mem_append.mp member with old | new
    · rw [active]
      exact ActivatedCombatMembership.reference_extended g r (Foundation.other g.active) bid objects (combat.blockerRefs c old bid hbid)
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

@[step] theorem membership (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (combat : ActivatedCombatMembership.Valid g)
    (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (actor : g.actor = g.active) (id : U8) (member : Action.Attack id ∈ CombatAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ ActivatedCombatMembership.Valid r.2 ⦄ := by
  have eligible : Action.Attack id ∈ CombatMenus.attacks g.combat.val (seat g).board.val := by
    simpa [CombatAPI.attackMenu] using member
  obtain ⟨q,hq,qid,nonland,untapped,sick,fresh⟩ := (CombatMenus.attack_mem _ _ _).mp eligible
  have physical : q.token = none := by
    cases act : g.actor <;> simp [seat,OpeningRound.get,actorFin,act] at hq
    · exact domain.state.core.plain.1 0 q hq
    · exact domain.state.core.plain.1 1 q hq
  have nonland : ¬TwoDeck.land q.card.val := by simpa [physical,TwoDeck.land] using nonland
  have reference : ActivatedCombatMembership.Reference g g.active id.val := by
    refine ⟨q,?_,by rw [qid],nonland⟩
    simpa only [AdvancedSurvivors.board,← actor,DeploymentAPI.seat_at] using hq
  have freshId : id.val ∉ ((g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker) := by
    intro member
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp member
    obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hc
    have same : old.attacker = id := UScalar.eq_of_val_eq eq
    apply fresh
    exact List.mem_map.mpr ⟨old,hold,same.trans qid.symm⟩
  apply WP.spec_mono (CombatAPI.attack g (attack_domain decks g domain live phase point) id domain.state.geometry.combat member)
  rintro r ⟨ok,index,p,board,cs,hi,selected,hid,hboard,hcs,state⟩
  have keys := ActivatedResourceFrames.paid_keys (seat g).board index p
    (!(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance) selected
  have keysEq : board.val.map SpellObjects.key = (seat g).board.val.map SpellObjects.key := by
    simpa only [alloc.vec.Vec.set_val_eq,← hboard] using keys
  have forward : ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SpellObjects.key).Sublist
      (r.2.seats.val[i.val].board.val.map SpellObjects.key) := by
    rw [state]
    intro i
    fin_cases i <;> cases act : g.actor <;>
      simp [seat,OpeningRound.get,actorFin,actorIndex,act,Array.set_val_eq] at keysEq ⊢
    all_goals rw [keysEq]
  have active : r.2.active = g.active := by rw [state]
  have newReference := ActivatedCombatMembership.reference_extended g r.2 g.active id.val forward reference
  exact ⟨ok,appended g r.2 combat forward active id freshId (by simpa only [active] using newReference)
    (by simpa only [state] using hcs)⟩

#print axioms board_bound
#print axioms board_cards
#print axioms attack_domain
#print axioms applies
#print axioms appended
#print axioms membership
end ActivatedAttack
