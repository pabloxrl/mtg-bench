import ManaDeployment

open Aeneas Aeneas.Std mtg_engine
namespace ManaTransport
open ManaObservation ManaView

theorem refl (g : Game) : Same g g := by
  constructor <;> first | rfl | intro p; rfl | intro p; exact ⟨rfl,rfl⟩

/-- Deployment transports equivalent source states when their selected payment
boards are equivalent. All non-board fields and ordered zones are exact. -/
theorem deployment {g h i land a b ga hb} (e : Same g h)
    (ha : DeploymentAPI.Effect g i land a ga) (hh : DeploymentAPI.Effect h i land b hb)
    (he : Equivalent (Deployment.tapped (DeploymentAPI.seat g).board.val a)
      (Deployment.tapped (DeploymentAPI.seat h).board.val b)) : Same ga hb := by
  have hhand : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
    rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
    exact e.hand g.actor
  have hentry : DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]! =
      DeploymentAPI.entry h (DeploymentAPI.seat h).hand.val[i.val]! := by
    simp only [DeploymentAPI.entry,e.nextId,hhand]
  obtain ⟨handa,ba,na,hha,hba,hna,rfl⟩ := ha
  obtain ⟨handb,bb,nb,hhb,hbb,hnb,rfl⟩ := hh
  have hsamehand : handa = handb := by
    apply alloc.vec.Vec.ext
    rw [hha,hhb,hhand]
  have hsamenext : na = nb := by
    apply UScalar.eq_of_val_eq
    rw [hna,hnb,e.nextId]
  have hboards : Equivalent ba.val bb.val := by
    constructor
    · rw [hba,hbb]
      simp only [board,List.map_append,hentry]
      exact congrArg (· ++ [permanent (DeploymentAPI.entry h (DeploymentAPI.seat h).hand.val[i.val]!)]) he.1
    · rw [hba,hbb,ManaGame.ready_append,ManaGame.ready_append,he.2,hentry]
  constructor
  · exact e.actor
  · exact e.active
  · exact e.turn
  · exact e.phase
  · exact e.rng
  · exact hsamenext
  · simp only [e.land]
  · exact e.combat
  · exact e.kept
  · exact e.declarations
  · exact e.mulligans
  · exact e.bottom
  · exact e.outcome
  all_goals try exact e.first_step
  all_goals try exact e.early
  all_goals
    intro p
    have hl := e.life p
    have hh := e.hand p
    have hlib := e.library p
    have hgrave := e.graveyard p
    have hb := e.boards p
    have ha := e.actor
    cases hgactor : g.actor <;> cases hhactor : h.actor <;> cases p <;>
      simp_all [TurnCleanup.seatAt,ManaGame.boardAt,TwoDeck.player,TwoDeck.atPlayer,
        OpeningTransition.actorIndex,Array.set_val_eq,DeploymentAPI.seat,
        OpeningRound.get,OpeningTransition.actorFin,Equivalent]

theorem legal {decks g h p a} (e : Same g h) (hg : DeploymentInvariant.Inv decks g)
    (hl : InterfaceAPI.Legal g p a) : InterfaceAPI.Legal h p a := by
  obtain ⟨ho,hp,actions,hm,ha⟩ := hl
  exact ⟨by simpa only [e.outcome] using ho,hp.trans e.actor,actions,menu_transport e hg hm,ha⟩

theorem seat_boards {g h} (e : Same g h) :
    Equivalent (DeploymentAPI.seat g).board.val (DeploymentAPI.seat h).board.val := by
  rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
  exact e.boards g.actor

theorem paid {a b : List Permanent} {ids js : List Nat} (e : Equivalent a b)
    (hi : ids.Nodup) (hj : js.Nodup) (hlen : ids.length = js.length)
    (hids : ∀ i ∈ ids, i < a.length ∧ Mana.availableAt a i = true)
    (hjs : ∀ i ∈ js, i < b.length ∧ Mana.availableAt b i = true) :
    Equivalent (Deployment.tapped a ids) (Deployment.tapped b js) := by
  constructor
  · rw [tapped_board a ids hids,tapped_board b js hjs,e.1]
  · rw [ManaGame.ready_tapped a ids hi hids,ManaGame.ready_tapped b js hj hjs,hlen,e.2]

/-- Subsequent actual casts preserve the full payment-choice relation. Success
in the first game forces success in the related game through menu transport. -/
theorem cast {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actor : Player) (i : Usize) :
    (do let a ← Game.apply g actor (.Cast i)
        let b ← Game.apply h actor (.Cast i)
        .ok (a,b)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ Same r.1.2 r.2.2 ⦄ := by
  step with Composition.step_refines hg actor (.Cast i) as ⟨ra,ha,hga⟩
  step with Composition.step_refines hh actor (.Cast i) as ⟨rb,hb',hhb⟩
  intro hok
  have hok' := hb'.1.mpr (legal e hg.state.toInv (ha.1.mp hok))
  obtain ⟨ids,hpay,he⟩ := ha.2.2 hok
  obtain ⟨js,hpay',he'⟩ := hb'.2.2 hok'
  have hs := Mana.payment_sound _ _ _ hpay
  have hs' := Mana.payment_sound _ _ _ hpay'
  have hhand : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
    rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
    exact e.hand g.actor
  have hlen : ids.length = js.length := by rw [hs.2.1,hs'.2.1,hhand]
  exact ⟨hok',deployment e he he' (paid (seat_boards e) hs.1 hs'.1 hlen hs.2.2.1 hs'.2.2.1)⟩

theorem play_land {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actor : Player) (i : Usize) :
    (do let a ← Game.apply g actor (.PlayLand i)
        let b ← Game.apply h actor (.PlayLand i)
        .ok (a,b)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ Same r.1.2 r.2.2 ⦄ := by
  step with Composition.step_refines hg actor (.PlayLand i) as ⟨ra,ha,hga⟩
  step with Composition.step_refines hh actor (.PlayLand i) as ⟨rb,hb',hhb⟩
  intro hok
  have hok' := hb'.1.mpr (legal e hg.state.toInv (ha.1.mp hok))
  have he : Equivalent (Deployment.tapped (DeploymentAPI.seat g).board.val [])
      (Deployment.tapped (DeploymentAPI.seat h).board.val []) := by
    simpa only [Deployment.tapped_nil] using seat_boards e
  exact ⟨hok',deployment e (ha.2.2 hok) (hb'.2.2 hok') he⟩

end ManaTransport
