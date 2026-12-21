import ManaCastTransport
import ManaColorObservation

open Aeneas Aeneas.Std mtg_engine
namespace ManaTransport
open ManaObservation ManaView

theorem refl (g : Game) : Same g g := by
  constructor <;> first | rfl | intro p; rfl | intro p; exact ⟨rfl,rfl⟩ | intro p; exact ⟨rfl,fun _ => rfl⟩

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
  obtain ⟨rfl,rfl,handa,ba,na,hha,hba,hna,rfl⟩ := ha
  obtain ⟨_,rfl,handb,bb,nb,hhb,hbb,hnb,rfl⟩ := hh
  have hsamehand : handa = handb := by
    apply alloc.vec.Vec.ext
    rw [hha,hhb,hhand]
  have hsamenext : na = nb := by
    apply UScalar.eq_of_val_eq
    rw [hna,hnb,e.nextId]
  simp only [Deployment.tapped_nil] at he
  have hboards : Equivalent ba.val bb.val := by
    constructor
    · rw [hba,hbb]
      simp only [board,List.map_append,hentry]
      exact congrArg (· ++ [permanent (DeploymentAPI.entry h (DeploymentAPI.seat h).hand.val[i.val]!)]) he.1
    · rw [hba,hbb,ManaGame.ready_append,ManaGame.ready_append,he.2,hentry]
  have colors_before : ManaColorResources.Equivalent (DeploymentAPI.seat g).board.val
      (DeploymentAPI.seat h).board.val := by
    have colors := e.colors g.actor
    have actor := e.actor
    cases ga : g.actor <;> cases hb : h.actor <;>
      simp_all [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,
        DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player]
  have colors_after : ManaColorResources.Equivalent ba.val bb.val := by
    rw [hba,hbb,hentry]
    exact ManaColorObservation.append colors_before _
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
  all_goals try exact e.priority_point
  all_goals try exact e.mana
  all_goals try exact e.stack
  all_goals try (rw [e.priority])
  all_goals
    intro p
    have hl := e.life p
    have hh := e.hand p
    have hlib := e.library p
    have hgrave := e.graveyard p
    have hb := e.boards p
    have colors := e.colors p
    have ha := e.actor
    cases hgactor : g.actor <;> cases hhactor : h.actor <;> cases p <;>
      simp_all [TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,TwoDeck.player,TwoDeck.atPlayer,
        OpeningTransition.actorIndex,Array.set_val_eq,DeploymentAPI.seat,
        OpeningRound.get,OpeningTransition.actorFin,Equivalent]

def NonMana (action : Action) : Prop := ∀ id, action ≠ .ActivateMana id

theorem action_equal {a b} (nonmana : NonMana a)
    (labels : InteractionDecisionProjection.decision a = InteractionDecisionProjection.decision b) : a = b := by
  cases a <;> cases b <;> simp_all [NonMana,InteractionDecisionProjection.decision]
  exact nonmana _ rfl

/-- Non-mana choices transport exactly. Mana-source choices use their explicit
correspondence witness instead of falsely equating source-ID menus. -/
theorem legal {decks decks' g h p a} (e : Same g h)
    (hg : DeploymentInvariant.Inv decks g) (hh : DeploymentInvariant.Inv decks' h)
    (nonmana : NonMana a) (hl : InterfaceAPI.Legal g p a) : InterfaceAPI.Legal h p a := by
  obtain ⟨live,actor,actions,menu,member⟩ := hl
  obtain ⟨other,actual,specified⟩ := InterfaceClone.returns (InterfaceMenu.total hh)
  obtain ⟨choice,offered,labels⟩ := InteractionDecisionProjection.offered
    (menu_transport e hg menu specified) member
  have same := action_equal nonmana labels
  subst choice
  exact ⟨by simpa only [e.outcome] using live,actor.trans e.actor,other.val,specified,offered⟩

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

/-- Paid creature casting uses the selected floating-pool payment, with no
implicit source taps. Both resulting states retain the same announced object. -/
theorem cast {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actor : Player) (i : Usize) (payment : interaction.ManaPool) :
    (do let a ← Game.apply g actor (.CastPaid i payment)
        let b ← Game.apply h actor (.CastPaid i payment)
        .ok (a,b)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ Same r.1.2 r.2.2 ⦄ := by
  step with Composition.step_refines hg actor (.CastPaid i payment) as ⟨ra,ha,hga⟩
  step with Composition.step_refines hh actor (.CastPaid i payment) as ⟨rb,hb,hhb⟩
  intro ok
  have other := hb.1.mpr (legal e hg.state.toInv hh.state.toInv (by intro id eq; cases eq) (ha.1.mp ok))
  exact ⟨other,ManaCastTransport.cast e (ha.2.2 ok) (hb.2.2 other)⟩

theorem targeted {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actor : Player) (i : Usize) (payment : interaction.ManaPool) (targets : Targets) :
    (do let a ← Game.apply g actor (.CastTargeted i payment targets)
        let b ← Game.apply h actor (.CastTargeted i payment targets)
        .ok (a,b)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ Same r.1.2 r.2.2 ⦄ := by
  step with Composition.step_refines hg actor (.CastTargeted i payment targets) as ⟨ra,ha,hga⟩
  step with Composition.step_refines hh actor (.CastTargeted i payment targets) as ⟨rb,hb,hhb⟩
  intro ok
  have other := hb.1.mpr (legal e hg.state.toInv hh.state.toInv (by intro id eq; cases eq) (ha.1.mp ok))
  exact ⟨other,ManaCastTransport.cast e (ha.2.2 ok) (hb.2.2 other)⟩

theorem play_land {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actor : Player) (i : Usize) :
    (do let a ← Game.apply g actor (.PlayLand i)
        let b ← Game.apply h actor (.PlayLand i)
        .ok (a,b)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ Same r.1.2 r.2.2 ⦄ := by
  step with Composition.step_refines hg actor (.PlayLand i) as ⟨ra,ha,hga⟩
  step with Composition.step_refines hh actor (.PlayLand i) as ⟨rb,hb,hhb⟩
  intro ok
  have other := hb.1.mpr (legal e hg.state.toInv hh.state.toInv (by intro id eq; cases eq) (ha.1.mp ok))
  have boards : Equivalent (Deployment.tapped (DeploymentAPI.seat g).board.val [])
      (Deployment.tapped (DeploymentAPI.seat h).board.val []) := by
    simpa only [Deployment.tapped_nil] using seat_boards e
  exact ⟨other,deployment e (ha.2.2 ok) (hb.2.2 other) boards⟩

end ManaTransport
