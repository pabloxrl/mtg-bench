import ManaDecisions

open Aeneas Aeneas.Std mtg_engine
namespace ManaBisim
open ManaObservation ManaView

theorem symm {g h} (e : Same g h) : Same h g := by
  constructor
  · exact e.actor.symm
  · exact e.active.symm
  · exact e.turn.symm
  · exact e.phase.symm
  · exact e.rng.symm
  · exact e.nextId.symm
  · exact e.land.symm
  · exact e.combat.symm
  · exact e.kept.symm
  · exact e.declarations.symm
  · exact e.mulligans.symm
  · exact e.bottom.symm
  · exact e.outcome.symm
  · intro p; exact (e.life p).symm
  · intro p; exact (e.hand p).symm
  · intro p; exact (e.library p).symm
  · intro p; exact (e.graveyard p).symm
  · intro p; exact ⟨(e.boards p).1.symm,(e.boards p).2.symm⟩
  · exact e.first_step.symm
  · exact e.early.symm

theorem seat_eq {s t : Seat} (hl : s.life = t.life) (hh : s.hand = t.hand)
    (hlib : s.library = t.library) (hg : s.graveyard = t.graveyard) (hb : s.board = t.board) : s = t := by
  cases s; cases t
  simp only [Seat.mk.injEq]
  exact ⟨hl,hh,hlib,hg,hb⟩

theorem game_eq {g h} (e : Same g h)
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

theorem opening_eq {decks g h} (e : Same g h) (hg : InterfaceSafety.Domain decks g)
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

def Opening : Action → Prop
  | .Keep | .Mulligan | .Bottom _ => True
  | _ => False

/-- The non-opening phases cannot accept an opening-only action. -/
theorem opening_phase {g actions a} (hm : InterfaceMenu.Menu g actions)
    (ha : a ∈ actions) (hoa : Opening a) : g.phase = .Mulligan ∨ g.phase = .Bottom := by
  cases ho : g.outcome with
  | some o => simp [InterfaceMenu.Menu,ho] at hm; simp_all
  | none =>
    cases hp : g.phase with
    | Mulligan | Bottom => simp
    | Main1 | Main2 =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rw [hm] at ha
      cases a <;> simp only [Opening] at hoa
      all_goals try contradiction
      all_goals
        simp only [DeploymentMenus.menu,DeploymentMenus.menuPrefix,List.mem_append,List.mem_cons,
          List.mem_singleton,reduceCtorEq,List.not_mem_nil,false_or,or_false,List.mem_flatMap] at ha
        obtain ⟨j,hj,hchoice⟩ := ha
        unfold DeploymentMenus.choices at hchoice
        split at hchoice
        · simp at hchoice
        · split_ifs at hchoice <;> simp_all
    | Attack =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rw [hm] at ha
      cases a <;> simp_all [Opening,CombatAPI.attackMenu,CombatMenus.attacks]
    | Block =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rw [hm] at ha
      cases a <;> simp only [Opening] at hoa
      all_goals try contradiction
      all_goals
        simp only [CombatAPI.blockMenu,CombatMenus.blocks,List.mem_append,List.mem_cons,
          List.mem_singleton,reduceCtorEq,List.not_mem_nil,false_or,or_false,List.mem_flatMap] at ha
        obtain ⟨p,hp,hchoice⟩ := ha
        unfold CombatMenus.blockChoices at hchoice
        split_ifs at hchoice <;> simp_all
    | Damage =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rcases hm with ⟨_,he⟩ | ⟨j,c,_,_,he⟩ <;> rw [he] at ha <;>
        cases a <;> simp_all [Opening,AdvancedMenus.choices]
    | Cleanup =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rw [hm] at ha
      cases a <;> simp_all [Opening,TurnMenus.discards]

theorem effects {decks decks' g h a ga hb} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (ham : a ∈ actions)
    (hno : ¬Opening a) (ha : Composition.Effect g a ga) (hb' : Composition.Effect h a hb) : Same ga hb := by
  cases a with
  | Keep | Mulligan | Bottom _ => exact False.elim (hno True.intro)
  | PlayLand i =>
    apply ManaTransport.deployment e ha hb'
    simpa only [Deployment.tapped_nil] using ManaTransport.seat_boards e
  | Cast i =>
    obtain ⟨ids,hpay,he⟩ := ha
    obtain ⟨js,hpay',he'⟩ := hb'
    have hs := Mana.payment_sound _ _ _ hpay
    have hs' := Mana.payment_sound _ _ _ hpay'
    have hhand : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
      rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
      exact e.hand g.actor
    have hlen : ids.length = js.length := by rw [hs.2.1,hs'.2.1,hhand]
    exact ManaTransport.deployment e he he'
      (ManaTransport.paid (ManaTransport.seat_boards e) hs.1 hs'.1 hlen hs.2.2.1 hs'.2.2.1)
  | Pass => exact ManaBoundary.pass e ha hb'
  | Attack attacker =>
    have hp := ManaHistory.menu_attack_phase hm ham
    have ho : g.outcome = none := by
      cases hv : g.outcome with
      | none => rfl
      | some o => simp [InterfaceMenu.Menu,hv] at hm; simp_all
    have hm' : actions = CombatAPI.attackMenu g := by simpa [InterfaceMenu.Menu,ho,hp] using hm
    have hmh := menu_transport e hg.state.toInv hm
    have hm'' : actions = CombatAPI.attackMenu h := by
      simpa only [InterfaceMenu.Menu,← e.outcome,← e.phase,ho,hp,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using hmh
    exact ManaDecisions.attack e hg.state.toInv hh.state.toInv (hm' ▸ ham) (hm'' ▸ ham) ha hb'
  | FinishAttacks => exact ManaBoundary.finish_attacks e ha hb'
  | Block _ _ => exact ManaDecisions.block e hg.state.toInv ha hb'
  | FinishBlocks => exact ManaDecisions.finish_blocks e ha hb'
  | Assign _ _ => exact ManaDecisions.assign e hg.state.toInv ha hb'
  | AssignPlayer _ => exact ManaDecisions.assign_player e hg.state.toInv ha hb'
  | Discard _ => exact ManaBoundary.discard e ha hb'
  | Concede => exact ManaBoundary.concede e ha hb'

/-- Every actual typed step preserves the relation, including rejected calls,
terminal calls, all phases and all combat branches. -/
theorem step {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (p : Player) (a : Action) :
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
    · intro ha; exact ht.1.1.mpr (ManaTransport.legal e hg.state.toInv (hs.1.1.mp ha))
    · intro hb; exact hs.1.1.mpr (ManaTransport.legal (symm e) hh.state.toInv (ht.1.1.mp hb))
  refine ⟨?_,hs.2,ht.2,hok⟩
  cases he : ra.1 with
  | Ok u =>
    cases u
    have he' := hok.mp he
    obtain ⟨ho,hp,actions,hm,ham⟩ := hs.1.1.mp he
    by_cases hoa : Opening a
    · have hsame := opening_eq e hg (opening_phase hm ham hoa) ho
      subst h
      have hr : ra = rb := Result.ok_injective (hra.symm.trans hrb)
      rw [hr]
      exact ManaTransport.refl _
    · exact effects e hg hh actions hm ham hoa (hs.1.2.2 he) (ht.1.2.2 he')
  | Err error =>
    cases he' : rb.1 with
    | Ok u => cases u; have := hok.mpr he'; simp_all
    | Err error' =>
      rw [hs.1.2.1 error he,ht.1.2.1 error' he']
      exact e

theorem history_total {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (xs : List (Player × Action)) :
    ∃ ga hb, InterfaceReplay.replay g xs = .ok ga ∧ InterfaceReplay.replay h xs = .ok hb ∧
      Same ga hb ∧ InterfaceSafety.Domain decks ga ∧ InterfaceSafety.Domain decks' hb := by
  induction xs generalizing g h with
  | nil => exact ⟨g,h,rfl,rfl,e,hg,hh⟩
  | cons x xs ih =>
    obtain ⟨ra,hra,hs⟩ := InterfaceClone.returns (Composition.step_refines hg x.1 x.2)
    obtain ⟨rb,hrb,ht⟩ := InterfaceClone.returns (Composition.step_refines hh x.1 x.2)
    have he := step e hg hh x.1 x.2
    rw [hra,hrb] at he
    simp only [bind_ok,WP.spec_ok] at he
    obtain ⟨ga,hb,hga,hhb,heq,hga',hhb'⟩ := ih he.1 hs.2 ht.2
    cases ra
    cases rb
    refine ⟨ga,hb,?_,?_,heq,hga',hhb'⟩
    · simp only [InterfaceReplay.replay,hra,bind_ok]
      exact hga
    · simp only [InterfaceReplay.replay,hrb,bind_ok]
      exact hhb

/-- The state relation is a bisimulation for arbitrary typed future logs, not
merely a single-payment affordability comparison. All API preconditions persist. -/
theorem future {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (xs : List (Player × Action)) :
    (do let ga ← InterfaceReplay.replay g xs
        let hb ← InterfaceReplay.replay h xs
        .ok (ga,hb)) ⦃ r => Same r.1 r.2 ∧
      InterfaceSafety.Domain decks r.1 ∧ InterfaceSafety.Domain decks' r.2 ∧
      Game.legal_actions r.1 = Game.legal_actions r.2 ∧
      ∀ viewer, (do let o ← Game.observe r.1 viewer; .ok (project o)) =
        (do let o ← Game.observe r.2 viewer; .ok (project o)) ⦄ := by
  obtain ⟨ga,hb,hga,hhb,he,hg',hh'⟩ := history_total e hg hh xs
  rw [hga,hhb]
  simp only [bind_ok,WP.spec_ok]
  exact ⟨he,hg',hh',actual_menus he hg'.state.toInv hh'.state.toInv,observations he hg' hh'⟩

/-- Both starting domains come from actual initialization and prior histories.
Any common future log preserves full projected observations and actual menus. -/
theorem initialized (seed seed' : U64) (decks decks' : Array cards.Deck 2#usize)
    (past past' futureLog : List (Player × Action)) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial past
        let initial' ← Game.new seed' decks'
        let h ← InterfaceReplay.replay initial' past'
        .ok (g,h)) ⦃ r => Same r.1 r.2 →
      (do let ga ← InterfaceReplay.replay r.1 futureLog
          let hb ← InterfaceReplay.replay r.2 futureLog
          .ok (ga,hb)) ⦃ final => Same final.1 final.2 ∧
        Game.legal_actions final.1 = Game.legal_actions final.2 ∧
        ∀ viewer, (do let o ← Game.observe final.1 viewer; .ok (project o)) =
          (do let o ← Game.observe final.2 viewer; .ok (project o)) ⦄ ⦄ := by
  step with Composition.initial_refines seed decks as ⟨initial,hi,hinit⟩
  step with Composition.history_refines hinit past as ⟨g,hpast,hg⟩
  step with Composition.initial_refines seed' decks' as ⟨initial',hi',hinit'⟩
  step with Composition.history_refines hinit' past' as ⟨h,hpast',hh⟩
  intro he
  apply WP.spec_mono (future he hg hh futureLog)
  rintro final ⟨he,hg,hh,hmenu,hobs⟩
  exact ⟨he,hmenu,hobs⟩

def FutureEquivalent (g h : Game) (xs : List (Player × Action)) : Prop :=
  (do let ga ← InterfaceReplay.replay g xs
      let hb ← InterfaceReplay.replay h xs
      .ok (ga,hb)) ⦃ r => Same r.1 r.2 ∧
    Game.legal_actions r.1 = Game.legal_actions r.2 ∧
    ∀ viewer, (do let o ← Game.observe r.1 viewer; .ok (project o)) =
      (do let o ← Game.observe r.2 viewer; .ok (project o)) ⦄

/-- Canonical selection is equivalent to every eligible payment choice for all
future typed histories and authorized projected observations. Alternative-state
existence, capacities and every future precondition are proved, not assumed. -/
theorem payment_futures (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g past) ⦃ g =>
      ∀ actor i, Game.apply g actor (.Cast i) ⦃ r => r.1 = .Ok () →
        ∀ explicit : List Nat, explicit.Nodup →
          explicit.length = ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]! →
          (∀ j ∈ explicit, j < (DeploymentAPI.seat g).board.val.length ∧
            Mana.availableAt (DeploymentAPI.seat g).board.val j = true) →
          ∃ alternative, DeploymentAPI.Effect g i false explicit alternative ∧
            ∀ futureLog, FutureEquivalent r.2 alternative futureLog ⦄ ⦄ := by
  apply WP.spec_mono (WP.spec_and (Composition.initialized_history seed decks past)
    (ManaDeployment.initialized_complete seed decks past))
  rintro g ⟨⟨initial,hi,history,h⟩,hchoice⟩ actor i
  apply WP.spec_mono (WP.spec_and (hchoice actor i) (Composition.step_refines h actor (.Cast i)))
  rintro r ⟨choices,hr⟩ hok explicit hn hlen hel
  obtain ⟨alternative,he,heq,hd,hmenu,hobs⟩ := choices hok explicit hn hlen hel
  refine ⟨alternative,he,?_⟩
  intro futureLog
  apply WP.spec_mono (future heq hr.2 hd futureLog)
  rintro final ⟨he,hg,hh,hmenu,hobs⟩
  exact ⟨he,hmenu,hobs⟩

end ManaBisim
