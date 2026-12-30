import ManaOpeningPhase
import ManaAbilityTransport

open Aeneas Aeneas.Std mtg_engine
namespace ManaBisim
open ManaObservation ManaView

theorem effects {decks decks' g h a ga hb} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (ham : a ∈ actions)
    (hno : ¬Opening a) (nonmana : ManaTransport.NonMana a)
    (ha : Composition.Effect g a ga) (hb' : Composition.Effect h a hb) : Same ga hb := by
  have live : g.outcome = none := by
    cases outcome : g.outcome with
    | none => rfl
    | some result => simp [InterfaceMenu.Menu,outcome] at hm; subst actions; simp at ham
  have live' : h.outcome = none := e.outcome.symm.trans live
  cases a with
  | PlaceTrigger _ _ | RemoveUnplaceableTrigger _ => exact False.elim ha
  | Keep | Mulligan | Bottom _ => exact False.elim (hno True.intro)
  | Activate id payment targets => exact ManaAbilityTransport.announces e (hg live) ha hb'
  | ActivateMana id => exact False.elim (nonmana id rfl)
  | PlayLand i =>
    apply ManaTransport.deployment e ha hb'
    simpa only [Deployment.tapped_nil] using ManaTransport.seat_boards e
  | CastPaid i payment => exact ManaCastTransport.cast e ha hb'
  | CastTargeted i payment targets => exact ManaCastTransport.cast e ha hb'
  | Pass => exact ManaBoundary.pass e (hg live).state.live.combat.turn.state.core (hh live').state.live.combat.turn.state.core ha hb'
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
    have transported := ManaTransport.legal e hg hh nonmana
      (show InterfaceAPI.Legal g g.actor (.Attack attacker) from ⟨ho,rfl,actions,hm,ham⟩)
    obtain ⟨_,_,other,menu,member⟩ := transported
    have hm'' : other = CombatAPI.attackMenu h := by
      simpa only [InterfaceMenu.Menu,← e.outcome,← e.phase,← e.priority_point,ho,hp,point,
        Option.isSome_none,Bool.false_eq_true,↓reduceIte] using menu
    exact ManaDecisions.attack e (hg live) (hh live') (hm' ▸ ham) (hm'' ▸ member) ha hb'
  | FinishAttacks => exact ManaBoundary.finish_attacks e ha hb'
  | Block _ _ => exact ManaDecisions.block e (hg live) ha hb'
  | FinishBlocks => exact ManaDecisions.finish_blocks e ha hb'
  | Assign _ _ => exact ManaDecisions.assign e (hg live) ha hb'
  | AssignPlayer _ => exact ManaDecisions.assign_player e (hg live) ha hb'
  | Discard _ => exact ManaBoundary.discard e ha hb'
  | Concede => exact ManaBoundary.concede e ha hb'

/-- Every non-mana call transports exactly, including rejected and terminal calls.
Source activations are handled separately with explicit corresponding IDs. -/
theorem nonmana_step {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (p : Player) (a : Action) (nonmana : ManaTransport.NonMana a) :
    (do let ra ← Game.apply g p a
        let rb ← Game.apply h p a
        .ok (ra,rb)) ⦃ r =>
      Same r.1.2 r.2.2 ∧ InterfaceSafety.Domain decks r.1.2 ∧
      InterfaceSafety.Domain decks' r.2.2 ∧ (r.1.1 = .Ok () ↔ r.2.1 = .Ok ()) ⦄ := by
  obtain ⟨ra,hra,hs⟩ := InterfaceClone.returns (Composition.step_refines hg p a)
  obtain ⟨rb,hrb,ht⟩ := InterfaceClone.returns (Composition.step_refines hh p a)
  rw [hra,hrb]
  simp only [bind_ok,WP.spec_ok]
  have hok : ra.1 = .Ok () ↔ rb.1 = .Ok () := by
    constructor
    · intro ha
      exact ht.1.1.mpr (ManaTransport.legal e hg hh nonmana (hs.1.1.mp ha))
    · intro hb
      exact hs.1.1.mpr (ManaTransport.legal (symm e) hh hg nonmana (ht.1.1.mp hb))
  refine ⟨?_,hs.2,ht.2,hok⟩
  cases he : ra.1 with
  | Ok u =>
    cases u
    have he' := hok.mp he
    obtain ⟨ho,hp,actions,hm,ham⟩ := hs.1.1.mp he
    by_cases hoa : Opening a
    · have hsame := opening_eq e hg (opening_phase hg hm ham hoa) ho
      subst h
      have hr : ra = rb := Result.ok_injective (hra.symm.trans hrb)
      rw [hr]
      exact ManaTransport.refl _
    · exact effects e hg hh actions hm ham hoa nonmana (hs.1.2.2 he) (ht.1.2.2 he')
  | Err error =>
    cases he' : rb.1 with
    | Ok u => cases u; have := hok.mpr he'; simp_all
    | Err error' =>
      rw [hs.1.2.1 error he,ht.1.2.1 error' he']
      exact e

/-- ID 255 is outside every initialized and preserved board, supplying a real
rejected source call when transporting a rejected source choice. -/
theorem invalid_source {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) :
    ¬InterfaceAPI.Legal g p (.ActivateMana 255#u8) := by
  intro legal
  obtain ⟨r,actual,spec⟩ := InterfaceClone.returns (Composition.step_refines h p (.ActivateMana 255#u8))
  have effect := spec.1.2.2 (spec.1.1.mpr legal)
  obtain ⟨n,source,next,lookup,identity,available,pool,frame⟩ := effect
  have member : source ∈ (AdvancedResolve.seatAt g g.actor).board.val := by
    simpa [DeploymentAPI.activation_seat,DeploymentAPI.seat_at,AdvancedResolve.seatAt] using
      List.mem_of_getElem? lookup
  have core := (h legal.1).state.live.combat.turn.state.core
  have bound : source.id.val < g.next_id.val := by
    apply core.structural.identities.below
    unfold InteractionIdentity.ids
    apply List.mem_append.mpr
    cases actor : g.actor
    · apply Or.inl
      apply List.mem_map.mpr
      exact ⟨source,by simpa only [AdvancedResolve.seatAt,actor,TwoDeck.atPlayer,TwoDeck.player] using member,rfl⟩
    · apply Or.inr
      apply List.mem_map.mpr
      exact ⟨source,by simpa only [AdvancedResolve.seatAt,actor,TwoDeck.atPlayer,TwoDeck.player] using member,rfl⟩
  have cap := ActivatedBudget.capacity _ g core.structural.inventory core.structural.allocation
  rw [identity] at bound
  norm_num at bound
  omega

end ManaBisim
