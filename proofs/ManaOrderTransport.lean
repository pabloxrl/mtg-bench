import ManaOrderCastTransport

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderTransport
open ManaObservation ManaOrder

theorem refl (g : Game) : State g g := by
  constructor <;> first | rfl | intro p; rfl | intro p; exact ⟨rfl,Nat.le_refl _⟩ | intro p; exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩

/-- Deployment transports equivalent source states when their selected payment
boards are equivalent. All non-board fields and ordered zones are exact. -/
theorem deployment {g h i land a b ga hb} (e : State g h)
    (ha : DeploymentAPI.Effect g i land a ga) (hh : DeploymentAPI.Effect h i land b hb)
    (he : Covers (Deployment.tapped (DeploymentAPI.seat g).board.val a)
      (Deployment.tapped (DeploymentAPI.seat h).board.val b)) : State ga hb := by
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
  have hboards : Covers ba.val bb.val := by
    constructor
    · rw [hba,hbb]
      simp only [board,List.map_append,hentry]
      exact congrArg (· ++ [permanent (DeploymentAPI.entry h (DeploymentAPI.seat h).hand.val[i.val]!)]) he.1
    · rw [hba,hbb,ManaGame.ready_append,ManaGame.ready_append,hentry]
      exact Nat.add_le_add_right he.2 _
  have colors_before : ManaColorOrder.Covers (DeploymentAPI.seat g).board.val
      (DeploymentAPI.seat h).board.val := by
    have colors := e.colors g.actor
    have actor := e.actor
    cases ga : g.actor <;> cases hb : h.actor <;>
      simp_all [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,
        DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player]
  have colors_after : ManaColorOrder.Covers ba.val bb.val := by
    rw [hba,hbb,hentry]
    exact ManaColorOrder.append colors_before _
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
        OpeningRound.get,OpeningTransition.actorFin,Covers]

theorem seat_boards {g h} (e : State g h) :
    Covers (DeploymentAPI.seat g).board.val (DeploymentAPI.seat h).board.val := by
  rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
  exact e.boards g.actor

/-- Paid creature casting uses the selected floating-pool payment, with no
implicit source taps. Both resulting states retain the same announced object. -/
theorem cast {decks decks' g h} (e : State g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actor : Player) (i : Usize) (payment : interaction.ManaPool) :
    (do let a ← Game.apply g actor (.CastPaid i payment)
        let b ← Game.apply h actor (.CastPaid i payment)
        .ok (a,b)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ State r.1.2 r.2.2 ⦄ := by
  step with Composition.step_refines hg actor (.CastPaid i payment) as ⟨ra,ha,hga⟩
  step with Composition.step_refines hh actor (.CastPaid i payment) as ⟨rb,hb,hhb⟩
  intro ok
  have other := hb.1.mpr (legal e hg.state.toInv hh.state.toInv (by intro id eq; cases eq) (ha.1.mp ok))
  exact ⟨other,ManaOrderCastTransport.cast e (ha.2.2 ok) (hb.2.2 other)⟩

theorem targeted {decks decks' g h} (e : State g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actor : Player) (i : Usize) (payment : interaction.ManaPool) (targets : Targets) :
    (do let a ← Game.apply g actor (.CastTargeted i payment targets)
        let b ← Game.apply h actor (.CastTargeted i payment targets)
        .ok (a,b)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ State r.1.2 r.2.2 ⦄ := by
  step with Composition.step_refines hg actor (.CastTargeted i payment targets) as ⟨ra,ha,hga⟩
  step with Composition.step_refines hh actor (.CastTargeted i payment targets) as ⟨rb,hb,hhb⟩
  intro ok
  have other := hb.1.mpr (legal e hg.state.toInv hh.state.toInv (by intro id eq; cases eq) (ha.1.mp ok))
  exact ⟨other,ManaOrderCastTransport.cast e (ha.2.2 ok) (hb.2.2 other)⟩

theorem play_land {decks decks' g h} (e : State g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actor : Player) (i : Usize) :
    (do let a ← Game.apply g actor (.PlayLand i)
        let b ← Game.apply h actor (.PlayLand i)
        .ok (a,b)) ⦃ r => r.1.1 = .Ok () → r.2.1 = .Ok () ∧ State r.1.2 r.2.2 ⦄ := by
  step with Composition.step_refines hg actor (.PlayLand i) as ⟨ra,ha,hga⟩
  step with Composition.step_refines hh actor (.PlayLand i) as ⟨rb,hb,hhb⟩
  intro ok
  have other := hb.1.mpr (legal e hg.state.toInv hh.state.toInv (by intro id eq; cases eq) (ha.1.mp ok))
  have boards : Covers (Deployment.tapped (DeploymentAPI.seat g).board.val [])
      (Deployment.tapped (DeploymentAPI.seat h).board.val []) := by
    simpa only [Deployment.tapped_nil] using seat_boards e
  exact ⟨other,deployment e (ha.2.2 ok) (hb.2.2 other) boards⟩

end ManaOrderTransport
