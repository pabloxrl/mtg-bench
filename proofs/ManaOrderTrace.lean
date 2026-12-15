import ManaOrderDecisions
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
  exact ⟨he,e.active,e.actor,e.turn,e.phase,e.rng,e.nextId,e.land,e.combat,e.first_step,e.early,
    e.kept,e.declarations,e.mulligans,e.bottom,e.outcome⟩

theorem opening_eq {decks g h} (e : State g h) (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Mulligan ∨ g.phase = .Bottom) (ho : g.outcome = none) : g = h := by
  have hi := hg.opening hp ho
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
    (hno : ¬Opening a) (ha : Composition.Effect g a ga) (hb' : Composition.Effect h a hb) : State ga hb := by
  cases a with
  | Keep | Mulligan | Bottom _ => exact False.elim (hno True.intro)
  | PlayLand i =>
    apply ManaOrderTransport.deployment e ha hb'
    simpa only [Deployment.tapped_nil] using ManaOrderTransport.seat_boards e
  | Cast i =>
    obtain ⟨ids,hpay,he⟩ := ha
    obtain ⟨js,hpay',he'⟩ := hb'
    have hs := Mana.payment_sound _ _ _ hpay
    have hs' := Mana.payment_sound _ _ _ hpay'
    have hhand : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
      rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
      exact e.hand g.actor
    have hlen : ids.length = js.length := by rw [hs.2.1,hs'.2.1,hhand]
    exact ManaOrderTransport.deployment e he he'
      (ManaOrder.paid (ManaOrderTransport.seat_boards e) hs.1 hs'.1 hlen hs.2.2.1 hs'.2.2.1)
  | Pass => exact ManaOrderBoundary.pass e ha hb'
  | Attack attacker =>
    have hp := ManaHistory.menu_attack_phase hm ham
    have ho : g.outcome = none := by
      cases hv : g.outcome with
      | none => rfl
      | some o => simp [InterfaceMenu.Menu,hv] at hm; simp_all
    have hm' : actions = CombatAPI.attackMenu g := by simpa [InterfaceMenu.Menu,ho,hp] using hm
    have hmh := other_menu e hg.state.toInv (by simp [hp]) hm
    have hm'' : actions = CombatAPI.attackMenu h := by
      simpa only [InterfaceMenu.Menu,← e.outcome,← e.phase,ho,hp,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using hmh
    exact ManaOrderDecisions.attack e hg.state.toInv hh.state.toInv (hm' ▸ ham) (hm'' ▸ ham) ha hb'
  | FinishAttacks => exact ManaOrderBoundary.finish_attacks e ha hb'
  | Block _ _ => exact ManaOrderDecisions.block e hg.state.toInv ha hb'
  | FinishBlocks => exact ManaOrderDecisions.finish_blocks e ha hb'
  | Assign _ _ => exact ManaOrderDecisions.assign e hg.state.toInv ha hb'
  | AssignPlayer _ => exact ManaOrderDecisions.assign_player e hg.state.toInv ha hb'
  | Discard _ => exact ManaOrderBoundary.discard e ha hb'
  | Concede => exact ManaOrderBoundary.concede e ha hb'

/-- Budget inclusion preserves successful actions. Rejections are deliberately
not equated: the state with more mana may allow a previously unaffordable cast. -/
theorem step {decks decks' g h} (e : State g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (p : Player) (a : Action) :
    (do let ra ← Game.apply g p a
        let rb ← Game.apply h p a
        .ok (ra,rb)) ⦃ r =>
      InterfaceSafety.Domain decks r.1.2 ∧ InterfaceSafety.Domain decks' r.2.2 ∧
      (r.1.1 = .Ok () → r.2.1 = .Ok () ∧ State r.1.2 r.2.2) ⦄ := by
  obtain ⟨ra,hra,hs⟩ := InterfaceClone.returns (Composition.step_refines hg p a)
  obtain ⟨rb,hrb,ht⟩ := InterfaceClone.returns (Composition.step_refines hh p a)
  rw [hra,hrb]
  simp only [bind_ok,WP.spec_ok]
  refine ⟨hs.2,ht.2,?_⟩
  intro he
  have he' := ht.1.1.mpr (legal e hg.state.toInv (hs.1.1.mp he))
  refine ⟨he',?_⟩
  obtain ⟨ho,hp,actions,hm,ham⟩ := hs.1.1.mp he
  by_cases hoa : Opening a
  · have hsame := opening_eq e hg (opening_phase hm ham hoa) ho
    subst h
    have hr : ra = rb := Result.ok_injective (hra.symm.trans hrb)
    rw [hr]
    exact ManaOrderTransport.refl _
  · exact effects e hg hh actions hm ham hoa (hs.1.2.2 he) (ht.1.2.2 he')

/-- Every successful continuation in the smaller-budget state is realized by
actual extracted calls in the larger-budget state, preserving complete ordered
zones and outcomes. Only interchangeable land taps and their budget may differ. -/
theorem successful {decks decks' g h xs last} (e : State g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (run : DecisionTrace.Execution g xs last) :
    ∃ last', DecisionTrace.Execution h xs last' ∧ State last last' ∧
      InterfaceSafety.Domain decks last ∧ InterfaceSafety.Domain decks' last' := by
  induction run generalizing h with
  | nil g => exact ⟨h,.nil h,e,hg,hh⟩
  | @cons g a middle xs last hr tail ih =>
    obtain ⟨⟨result,other⟩,ht,hother⟩ := InterfaceClone.returns
      (Composition.step_refines hh g.actor a)
    have he := step e hg hh g.actor a
    rw [hr,ht] at he
    simp only [bind_ok,WP.spec_ok] at he
    have hok := (he.2.2 True.intro).1
    have hrel := (he.2.2 True.intro).2
    obtain ⟨last',hex,hs,hg',hh'⟩ := ih hrel he.1 he.2.1
    rw [hok,e.actor] at ht
    have hx : DecisionTrace.Execution h ((g.actor,a)::xs) last' := by
      rw [e.actor]
      exact .cons ht hex
    exact ⟨last',hx,hs,hg',hh'⟩

end ManaOrderTrace
