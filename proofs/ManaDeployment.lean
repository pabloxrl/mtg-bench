import ManaView

open Aeneas Aeneas.Std mtg_engine
namespace ManaDeployment
open ManaObservation ManaView

/-- Alternative legal choices of basic lands preserve the complete game-state
relation after the same deployment, including all hidden ordered zones and RNG. -/
theorem same {g i land a b ga gb}
    (ha : DeploymentAPI.Effect g i land a ga) (hb : DeploymentAPI.Effect g i land b gb)
    (he : Equivalent (Deployment.tapped (DeploymentAPI.seat g).board.val a)
      (Deployment.tapped (DeploymentAPI.seat g).board.val b)) : Same ga gb := by
  obtain ⟨handa,ba,na,hha,hba,hna,rfl⟩ := ha
  obtain ⟨handb,bb,nb,hhb,hbb,hnb,rfl⟩ := hb
  have hh : handa = handb := by apply alloc.vec.Vec.ext; exact hha.trans hhb.symm
  have hn : na = nb := UScalar.eq_of_val_eq (hna.trans hnb.symm)
  subst handb nb
  have hboards : Equivalent ba.val bb.val := by
    constructor
    · rw [hba,hbb]
      simp only [board,List.map_append]
      exact congrArg (· ++ [permanent (DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!)]) he.1
    · rw [hba,hbb,ManaGame.ready_append,ManaGame.ready_append,he.2]
  constructor <;> try rfl
  all_goals
    intro p
    cases hp : g.actor <;> cases p <;>
      simp_all [TurnCleanup.seatAt,ManaGame.boardAt,TwoDeck.player,TwoDeck.atPlayer,
        OpeningTransition.actorIndex,Array.set_val_eq,DeploymentAPI.seat,
        OpeningRound.get,OpeningTransition.actorFin,Equivalent]

/-- The alternative independent deployment has every downstream API precondition;
none is assumed merely because its payment differs from the canonical one. -/
theorem domain {decks g i land ids after} (h : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (hi : i.val < (DeploymentAPI.seat g).hand.length)
    (he : DeploymentAPI.Effect g i land ids after) : InterfaceSafety.Domain decks after := by
  have d := DeploymentInvariant.domain h.state.toInv hp ho
  refine ⟨⟨DeploymentInvariant.preserves h.state.toInv d i land ids after hi he,
    TurnFrames.frame_budget h.state.draws ho (TurnFrames.deployment_frame he)⟩,?_⟩
  have hc : InterfaceClosed.Closed g := by rcases hp with hp | hp <;> simp [InterfaceClosed.Closed,hp]
  have hn := InterfaceClosed.deployment he hc
  intro hopen hout
  rcases hopen with h1 | h2
  · exact False.elim (hn.1 h1)
  · exact False.elim (hn.2 h2)

/-- The alternative transition exists as a bounded typed state; the comparison
theorem does not rely on an uninhabited alternative-effect premise. -/
theorem exists_effect {decks g} (h : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (i : Usize) (hi : i.val < (DeploymentAPI.seat g).hand.length)
    (land : Bool) (ids : List Nat) : ∃ after, DeploymentAPI.Effect g i land ids after := by
  have d := DeploymentInvariant.domain h.state.toInv hp ho
  have hn := DeploymentInvariant.id_capacity h.state.toInv d.actor i hi
  let hand := alloc.vec.Vec.from ((DeploymentAPI.seat g).hand.val.eraseIdx i.val)
    (by have hb := d.hand_bound; have he := List.length_eraseIdx_le (DeploymentAPI.seat g).hand.val i.val; scalar_tac)
  let board := alloc.vec.Vec.from (Deployment.tapped (DeploymentAPI.seat g).board.val ids ++
    [DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!])
    (by have hb := d.board_bound; simp only [List.length_append,Deployment.tapped_length,List.length_singleton]; scalar_tac)
  let next := U8.ofNat (g.next_id.val+1) (by scalar_tac)
  let updated : Seat := {DeploymentAPI.seat g with hand,board}
  let after : Game := { g with
    seats := g.seats.set (OpeningTransition.actorIndex g.actor) updated
    next_id := next
    land_played := if land then true else g.land_played }
  refine ⟨after,hand,board,next,?_,?_,?_,rfl⟩
  · simp only [hand,alloc.vec.Vec.from_val]
  · simp only [board,alloc.vec.Vec.from_val]
  · simp only [next]; scalar_tac

/-- Actual canonical payment and every explicit eligible equal-cost payment
agree on complete projected observations and all subsequent legal menus. -/
theorem cast_choices {decks g} (h : InterfaceSafety.Domain decks g) (actor : Player) (i : Usize) :
    Game.apply g actor (.Cast i) ⦃ r => r.1 = .Ok () →
      ∀ explicit : List Nat, explicit.Nodup →
        explicit.length = ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]! →
        (∀ j ∈ explicit, j < (DeploymentAPI.seat g).board.val.length ∧
          Mana.availableAt (DeploymentAPI.seat g).board.val j = true) →
        ∀ alternative, DeploymentAPI.Effect g i false explicit alternative →
          Same r.2 alternative ∧ InterfaceSafety.Domain decks alternative ∧
          Game.legal_actions r.2 = Game.legal_actions alternative ∧
          ∀ viewer, (do let o ← Game.observe r.2 viewer; .ok (project o)) =
            (do let o ← Game.observe alternative viewer; .ok (project o)) ⦄ := by
  apply WP.spec_mono (Composition.step_refines h actor (.Cast i))
  intro r hr hok explicit hn hlen hel alternative he
  obtain ⟨ho,ha,actions,hm,hmem⟩ := hr.1.1.mp hok
  have hp := Priority.menu_cast_main hm hmem
  have d := DeploymentInvariant.domain h.state.toInv hp ho
  have hmenu : actions = DeploymentMenus.menu g := by
    rcases hp with hp | hp <;> simpa [InterfaceMenu.Menu,ho,hp] using hm
  have hi := ((DeploymentMenus.cast_mem g i
    (by simpa [DeploymentAPI.seat_at] using d.hand_bound)).mp (hmenu ▸ hmem)).1
  have hi' : i.val < (DeploymentAPI.seat g).hand.length := by simpa [DeploymentAPI.seat_at] using hi
  obtain ⟨ids,hpay,hactual⟩ := hr.1.2.2 hok
  have hs := Mana.payment_sound _ _ _ hpay
  have hb : Equivalent (Deployment.tapped (DeploymentAPI.seat g).board.val ids)
      (Deployment.tapped (DeploymentAPI.seat g).board.val explicit) :=
    choices hs.1 hn (hs.2.1.trans hlen.symm) hs.2.2.1 hel
  have heq := same hactual he hb
  have hd := domain h hp ho hi' he
  exact ⟨heq,hd,actual_menus heq hr.2.state.toInv hd.state.toInv,observations heq hr.2 hd⟩

/-- The equal-payment observation equivalence originates in actual initialization
and arbitrary prior typed histories, including all deck pairings and mirrors. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ actor i, Game.apply g actor (.Cast i) ⦃ r => r.1 = .Ok () →
        ∀ explicit : List Nat, explicit.Nodup →
          explicit.length = ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]! →
          (∀ j ∈ explicit, j < (DeploymentAPI.seat g).board.val.length ∧
            Mana.availableAt (DeploymentAPI.seat g).board.val j = true) →
          ∀ alternative, DeploymentAPI.Effect g i false explicit alternative →
            Same r.2 alternative ∧ InterfaceSafety.Domain (OpeningRound.get decks) alternative ∧
            Game.legal_actions r.2 = Game.legal_actions alternative ∧
            ∀ viewer, (do let o ← Game.observe r.2 viewer; .ok (project o)) =
              (do let o ← Game.observe alternative viewer; .ok (project o)) ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks xs)
  rintro g ⟨initial,hi,history,h⟩
  exact cast_choices h

/-- Constructive alternative choices, retaining exact initialized provenance. -/
theorem initialized_complete (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ actor i, Game.apply g actor (.Cast i) ⦃ r => r.1 = .Ok () →
        ∀ explicit : List Nat, explicit.Nodup →
          explicit.length = ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]! →
          (∀ j ∈ explicit, j < (DeploymentAPI.seat g).board.val.length ∧
            Mana.availableAt (DeploymentAPI.seat g).board.val j = true) →
          ∃ alternative, DeploymentAPI.Effect g i false explicit alternative ∧
            Same r.2 alternative ∧ InterfaceSafety.Domain (OpeningRound.get decks) alternative ∧
            Game.legal_actions r.2 = Game.legal_actions alternative ∧
            ∀ viewer, (do let o ← Game.observe r.2 viewer; .ok (project o)) =
              (do let o ← Game.observe alternative viewer; .ok (project o)) ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks xs)
  rintro g ⟨initial,hi,history,h⟩ actor i
  apply WP.spec_mono (WP.spec_and (cast_choices h actor i) (Composition.step_refines h actor (.Cast i)))
  rintro r ⟨choices,hr⟩ hok explicit hn hlen hel
  obtain ⟨ho,ha,actions,hm,hmem⟩ := hr.1.1.mp hok
  have hp := Priority.menu_cast_main hm hmem
  have d := DeploymentInvariant.domain h.state.toInv hp ho
  have hmenu : actions = DeploymentMenus.menu g := by
    rcases hp with hp | hp <;> simpa [InterfaceMenu.Menu,ho,hp] using hm
  have hi := ((DeploymentMenus.cast_mem g i
    (by simpa [DeploymentAPI.seat_at] using d.hand_bound)).mp (hmenu ▸ hmem)).1
  obtain ⟨alternative,he⟩ := exists_effect h hp ho i (by simpa [DeploymentAPI.seat_at] using hi) false explicit
  exact ⟨alternative,he,choices hok explicit hn hlen hel alternative he⟩

end ManaDeployment
