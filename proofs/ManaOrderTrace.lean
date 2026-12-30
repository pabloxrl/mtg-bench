import ManaBisim
import ManaOrderPriorityTransport
import ManaOrderAbilityTransport
import ManaOrderSourceChoices
import DecisionTrace

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderTrace
open ManaObservation ManaOrder
open ManaBisim (Opening opening_phase)

theorem seat_eq {s t : Seat} (hl : s.life = t.life) (hh : s.hand = t.hand)
    (hlib : s.library = t.library) (hg : s.graveyard = t.graveyard) (hb : s.board = t.board) : s = t := by
  cases s; cases t
  simp only [Seat.mk.injEq]
  exact ⟨hl,hh,hlib,hg,hb⟩

theorem game_eq {g h} (e : State g h)
    (hb : ∀ p, (TurnCleanup.seatAt g p).board = (TurnCleanup.seatAt h p).board) : g = h := by
  have hs : ∀ p, TurnCleanup.seatAt g p = TurnCleanup.seatAt h p := by
    intro p
    exact seat_eq (e.life p) (e.hand p) (e.library p) (e.graveyard p) (hb p)
  have he : g.seats = h.seats := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hib : i < 2 := by scalar_tac
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exact hs .One
      · exact hs .Two
  cases g; cases h
  simp only [Game.mk.injEq]
  exact ⟨he,e.active,e.actor,e.turn,e.phase,e.rng,e.nextId,e.land,e.priority_point,e.mana,e.stack,e.triggers,e.priority,e.combat,e.first_step,e.early,
    e.kept,e.declarations,e.mulligans,e.bottom,e.outcome⟩

theorem opening_eq {decks g h} (e : State g h) (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Mulligan ∨ g.phase = .Bottom) (ho : g.outcome = none) : g = h := by
  have hi := (hg ho).opening hp
  apply game_eq e
  intro p
  have hb := (hi.seats (OpeningTransition.actorFin p)).board
  simp only [OpeningTransition.actor_get] at hb
  have he := (e.boards p).1
  change (TurnCleanup.seatAt g p).board.val = [] at hb
  simp only [ManaGame.boardAt,hb,board,List.map_nil,List.nil_eq,List.map_eq_nil_iff] at he
  apply alloc.vec.Vec.ext
  exact hb.trans he.symm

theorem effects {decks decks' g h a ga hb} (e : State g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (ham : a ∈ actions)
    (hno : ¬Opening a) (nonmana : ManaTransport.NonMana a)
    (ha : Composition.Effect g a ga) (hb' : Composition.Effect h a hb) : State ga hb := by
  have live : g.outcome = none := by
    cases outcome : g.outcome with
    | none => rfl
    | some result => simp [InterfaceMenu.Menu,outcome] at hm; subst actions; simp at ham
  have live' : h.outcome = none := e.outcome.symm.trans live
  cases a with
  | Keep | Mulligan | Bottom _ => exact False.elim (hno True.intro)
  | PlaceTrigger _ _ | RemoveUnplaceableTrigger _ => exact False.elim ha
  | Activate id payment targets => exact ManaOrderAbilityTransport.announces e (hg live) ha hb'
  | ActivateMana id => exact False.elim (nonmana id rfl)
  | PlayLand i =>
    apply ManaOrderTransport.deployment e ha hb'
    simpa only [Deployment.tapped_nil] using ManaOrderTransport.seat_boards e
  | CastPaid i payment => exact ManaOrderCastTransport.cast e ha hb'
  | CastTargeted i payment targets => exact ManaOrderCastTransport.cast e ha hb'
  | Pass => exact ManaOrderBoundary.pass e (hg live).state.live.combat.turn.state.core (hh live').state.live.combat.turn.state.core ha hb'
  | Attack attacker =>
    obtain ⟨point,phase⟩ := InteractionDecisionPhase.closed hg
      (a := .Attack attacker) trivial hm ham
    have hp : g.phase = .Attack := phase
    have ho : g.outcome = none := by
      cases hv : g.outcome with
      | none => rfl
      | some o => simp [InterfaceMenu.Menu,hv] at hm; subst actions; simp at ham
    have hm' : actions = CombatAPI.attackMenu g := by simpa [InterfaceMenu.Menu,ho,hp,point] using hm
    obtain ⟨actual,legal,specified⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total _ _ hh)
    have transported := ManaOrder.legal e hg hh nonmana
      (show InterfaceAPI.Legal g g.actor (.Attack attacker) from ⟨ho,rfl,actions,hm,ham⟩)
    obtain ⟨_,_,other,menu,member⟩ := transported
    have hm'' : other = CombatAPI.attackMenu h := by
      simpa only [InterfaceMenu.Menu,← e.outcome,← e.phase,← e.priority_point,ho,hp,point,
        Option.isSome_none,Bool.false_eq_true,↓reduceIte] using menu
    exact ManaOrderDecisions.attack e (hg live) (hh live') (hm' ▸ ham) (hm'' ▸ member) ha hb'
  | FinishAttacks => exact ManaOrderBoundary.finish_attacks e ha hb'
  | Block _ _ => exact ManaOrderDecisions.block e (hg live) ha hb'
  | FinishBlocks => exact ManaOrderDecisions.finish_blocks e ha hb'
  | Assign _ _ => exact ManaOrderDecisions.assign e (hg live) ha hb'
  | AssignPlayer _ => exact ManaOrderDecisions.assign_player e (hg live) ha hb'
  | Discard _ => exact ManaOrderBoundary.discard e ha hb'
  | Concede => exact ManaOrderBoundary.concede e ha hb'

/-- A successful call has an actual corresponding successful call. Concrete
source IDs may differ; all non-mana parameters and the deciding player agree. -/
theorem step {decks decks' g h} (e : State g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (p : Player) (a : Action) :
    Game.apply g p a ⦃ ra => InterfaceSafety.Domain decks ra.2 ∧
      (ra.1 = .Ok () → ∃ other after,
        InteractionDecisionProjection.decision a = InteractionDecisionProjection.decision other ∧
        Game.apply h p other = .ok (.Ok (),after) ∧ State ra.2 after ∧
        InterfaceSafety.Domain decks' after) ⦄ := by
  obtain ⟨ra,hra,hs⟩ := InterfaceClone.returns (Composition.step_refines hg p a)
  rw [hra,WP.spec_ok]
  refine ⟨hs.2,?_⟩
  intro ok
  obtain ⟨live,actor,actions,menu,member⟩ := hs.1.1.mp ok
  obtain ⟨right,actual,specified⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total _ _ hh)
  by_cases nonmana : ManaTransport.NonMana a
  · have inclusion := menu_transport e hg menu specified
    have offered := inclusion (List.mem_map.mpr ⟨a,member,rfl⟩)
    obtain ⟨other,offered,labels⟩ := List.mem_map.mp offered
    have eqAction := ManaTransport.action_equal nonmana labels.symm
    subst other
    obtain ⟨rb,hrb,ht⟩ := InterfaceClone.returns (Composition.step_refines hh p a)
    have success := ht.1.1.mpr ⟨by simpa only [e.outcome] using live,
      actor.trans e.actor,right.val,specified,offered⟩
    refine ⟨a,rb.2,rfl,?_,?_,ht.2⟩
    · rw [hrb]; cases rb; simp_all
    · by_cases opening : Opening a
      · have games := opening_eq e hg (opening_phase hg menu member opening) live
        subst h
        have same := Result.ok_injective (hra.symm.trans hrb)
        rw [same]
        exact ManaOrderTransport.refl _
      · exact effects e hg hh actions menu member opening nonmana (hs.1.2.2 ok) (ht.1.2.2 success)
  · have mana : ∃ id, a = .ActivateMana id := by
      simpa only [ManaTransport.NonMana,not_forall,not_not] using nonmana
    obtain ⟨id,rfl⟩ := mana
    have priority := InteractionTiming.choice_priority (a := .ActivateMana id) trivial menu member
    have priority' : InteractionInvariant.HasPriority h := by
      simpa only [InteractionInvariant.HasPriority,e.priority_point,e.phase] using priority
    obtain ⟨source,offered,matching⟩ := ManaOrderSourceChoices.corresponding e (hg live).state.live.combat.turn.state.core (hh (e.outcome.symm.trans live)).state.live.combat.turn.state.core
      (by simpa only [e.outcome] using live) priority' specified (hs.1.2.2 ok)
    obtain ⟨rb,hrb,ht⟩ := InterfaceClone.returns (Composition.step_refines hh p (.ActivateMana source))
    have success := ht.1.1.mpr ⟨by simpa only [e.outcome] using live,
      actor.trans e.actor,right.val,specified,offered⟩
    refine ⟨.ActivateMana source,rb.2,rfl,?_,?_,ht.2⟩
    · rw [hrb]; cases rb; simp_all
    · exact ManaOrderSourceTransport.activation hg e matching (hs.1.2.2 ok) (ht.1.2.2 success)

/-- Every successful continuation in the smaller-ready-budget state has a
concrete corresponding typed log in the larger-budget state. Payments, targets,
priority decisions and callers stay exact; source IDs are explicitly mapped. -/
theorem successful {decks decks' g h xs last} (e : State g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (run : DecisionTrace.Execution g xs last) :
    ∃ ys last', ManaBisim.Labels xs = ManaBisim.Labels ys ∧
      DecisionTrace.Execution h ys last' ∧ State last last' ∧
      InterfaceSafety.Domain decks last ∧ InterfaceSafety.Domain decks' last' := by
  induction run generalizing h with
  | nil g => exact ⟨[],h,rfl,.nil h,e,hg,hh⟩
  | @cons g a middle xs last hr tail ih =>
    have checked := step e hg hh g.actor a
    rw [hr,WP.spec_ok] at checked
    obtain ⟨other,after,labels,actual,same,domain⟩ := checked.2 rfl
    obtain ⟨ys,last',logs,execution,relation,leftDomain,rightDomain⟩ := ih same checked.1 domain
    refine ⟨(h.actor,other)::ys,last',?_,.cons ?_ execution,relation,leftDomain,rightDomain⟩
    · simp only [ManaBisim.Labels,List.map_cons,e.actor,labels]
      exact congrArg (List.cons (h.actor,InteractionDecisionProjection.decision other)) logs
    · simpa only [e.actor] using actual

end ManaOrderTrace
