import ManaActionTransport
import ManaDeployment
import ManaSourceChoices

open Aeneas Aeneas.Std mtg_engine
namespace ManaBisim
open ManaObservation ManaView InteractionDecisionProjection

/-- Correspondence preserves each caller and exact non-mana choice. A source
activation is transported to an actual source action, including rejected calls. -/
theorem step {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (p : Player) (a : Action) :
    Game.apply g p a ⦃ ra => ∃ other rb,
      decision a = decision other ∧ Game.apply h p other = .ok rb ∧
      Same ra.2 rb.2 ∧ InterfaceSafety.Domain decks ra.2 ∧
      InterfaceSafety.Domain decks' rb.2 ∧ (ra.1 = .Ok () ↔ rb.1 = .Ok ()) ⦄ := by
  obtain ⟨ra,hra,hs⟩ := InterfaceClone.returns (Composition.step_refines hg p a)
  rw [hra,WP.spec_ok]
  by_cases nonmana : ManaTransport.NonMana a
  · obtain ⟨rb,hrb,ht⟩ := InterfaceClone.returns (Composition.step_refines hh p a)
    have checked := nonmana_step e hg hh p a nonmana
    rw [hra,hrb] at checked
    simp only [bind_ok,WP.spec_ok] at checked
    exact ⟨a,rb,rfl,hrb,checked⟩
  · have mana : ∃ id, a = .ActivateMana id := by
      simpa only [ManaTransport.NonMana,not_forall,not_not] using nonmana
    obtain ⟨id,rfl⟩ := mana
    cases outcome : ra.1 with
    | Ok unit =>
      cases unit
      obtain ⟨live,actor,actions,menu,member⟩ := hs.1.1.mp outcome
      obtain ⟨right,actual,specified⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total _ _ hh)
      have priority := InteractionTiming.choice_priority (a := .ActivateMana id) trivial menu member
      have priority' : InteractionInvariant.HasPriority h := by
        simpa only [InteractionInvariant.HasPriority,e.priority_point,e.phase] using priority
      obtain ⟨source,offered,matching⟩ := ManaSourceChoices.corresponding e (hg live).state.live.combat.turn.state.core (hh (e.outcome.symm.trans live)).state.live.combat.turn.state.core
        (by simpa only [e.outcome] using live) priority' specified (hs.1.2.2 outcome)
      obtain ⟨rb,hrb,ht⟩ := InterfaceClone.returns (Composition.step_refines hh p (.ActivateMana source))
      have success := ht.1.1.mpr ⟨by simpa only [e.outcome] using live,
        actor.trans e.actor,right.val,specified,offered⟩
      exact ⟨.ActivateMana source,rb,rfl,hrb,
        ManaSourceTransport.activation hg e matching (hs.1.2.2 outcome) (ht.1.2.2 success),
        hs.2,ht.2,by simp only [outcome,success]⟩
    | Err error =>
      obtain ⟨rb,hrb,ht⟩ := InterfaceClone.returns (Composition.step_refines hh p (.ActivateMana 255#u8))
      have failed : rb.1 ≠ .Ok () := by
        intro success
        exact invalid_source hh p (ht.1.1.mp success)
      have state : rb.2 = h := by
        cases result : rb.1 with
        | Ok unit => cases unit; exact False.elim (failed result)
        | Err error' => exact ht.1.2.1 error' result
      refine ⟨.ActivateMana 255#u8,rb,rfl,hrb,?_,hs.2,ht.2,?_⟩
      · rw [hs.1.2.1 error outcome,state]
        exact e
      · simp only [outcome,reduceCtorEq,failed]

/-- Calls and all exact action labels are retained by a transported typed log.
Only concrete IDs of corresponding basic mana sources may differ. -/
def Labels (xs : List (Player × Action)) : List (Player × Decision) :=
  xs.map (fun call => (call.1,decision call.2))

theorem history_total {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (xs : List (Player × Action)) :
    ∃ ys ga hb, Labels xs = Labels ys ∧
      InterfaceReplay.replay g xs = .ok ga ∧ InterfaceReplay.replay h ys = .ok hb ∧
      Same ga hb ∧ InterfaceSafety.Domain decks ga ∧ InterfaceSafety.Domain decks' hb := by
  induction xs generalizing g h with
  | nil => exact ⟨[],g,h,rfl,rfl,rfl,e,hg,hh⟩
  | cons x xs ih =>
    obtain ⟨ra,hra,hs⟩ := InterfaceClone.returns (Composition.step_refines hg x.1 x.2)
    have checked := step e hg hh x.1 x.2
    rw [hra,WP.spec_ok] at checked
    obtain ⟨other,rb,labels,hrb,same,da,db,result⟩ := checked
    obtain ⟨ys,ga,hb,logs,hga,hhb,equivalent,gaDomain,hbDomain⟩ := ih same da db
    refine ⟨(x.1,other)::ys,ga,hb,?_,?_,?_,equivalent,gaDomain,hbDomain⟩
    · simp only [Labels,List.map_cons,Prod.mk.injEq,labels]
      exact congrArg (List.cons (x.1,decision other)) logs
    · cases ra
      simp only [InterfaceReplay.replay,hra,bind_ok]
      exact hga
    · cases rb
      simp only [InterfaceReplay.replay,hrb,bind_ok]
      exact hhb

/-- Arbitrary future calls have a concrete transported log, preserving rejection
atomicity, API conditions, projected menus and authorized observations. -/
def FutureEquivalent (g h : Game) (xs : List (Player × Action)) : Prop :=
  ∃ ys, Labels xs = Labels ys ∧
    (do let ga ← InterfaceReplay.replay g xs
        let hb ← InterfaceReplay.replay h ys
        .ok (ga,hb)) ⦃ r => Same r.1 r.2 ∧
      menu_view r.1 = menu_view r.2 ∧
      ∀ viewer, (do let o ← Game.observe r.1 viewer; .ok (project o)) =
        (do let o ← Game.observe r.2 viewer; .ok (project o)) ⦄

theorem future {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (xs : List (Player × Action)) : FutureEquivalent g h xs := by
  obtain ⟨ys,ga,hb,labels,hga,hhb,same,da,db⟩ := history_total e hg hh xs
  refine ⟨ys,labels,?_⟩
  rw [hga,hhb]
  simp only [bind_ok,WP.spec_ok]
  exact ⟨same,actual_menus same da db,observations same da db⟩

/-- Both starting domains come from actual initialization and prior histories. -/
theorem initialized (seed seed' : U64) (decks decks' : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (legacy' : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks')))
    (past past' futureLog : List (Player × Action)) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial past
        let initial' ← Game.new seed' decks'
        let h ← InterfaceReplay.replay initial' past'
        .ok (g,h)) ⦃ r => Same r.1 r.2 → FutureEquivalent r.1 r.2 futureLog ⦄ := by
  step with Composition.initial_refines seed decks legacy as ⟨initial,hi,hinit⟩
  step with Composition.history_refines hinit past as ⟨g,hpast,hg⟩
  step with Composition.initial_refines seed' decks' legacy' as ⟨initial',hi',hinit'⟩
  step with Composition.history_refines hinit' past' as ⟨h,hpast',hh⟩
  intro same
  exact future same hg hh futureLog

/-- Alternative payments start with real legal source actions. Every subsequent
explicit payment, target choice and priority decision remains represented. -/
theorem payment_futures (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g past) ⦃ g =>
      ∀ (actions : alloc.vec.Vec Action), Game.legal_actions g = .ok actions →
        ∀ left right, Action.ActivateMana left ∈ actions.val → Action.ActivateMana right ∈ actions.val →
          ManaSourceTransport.SourceMatch g left g right →
          (do let a ← Game.apply g g.actor (.ActivateMana left)
              let b ← Game.apply g g.actor (.ActivateMana right)
              .ok (a,b)) ⦃ r => r.1.1 = .Ok () ∧ r.2.1 = .Ok () ∧
                ∀ futureLog, FutureEquivalent r.1.2 r.2.2 futureLog ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy past)
  rintro g ⟨initial,hi,history,h⟩ actions menu left right lm rm matching
  apply WP.spec_mono (ManaDeployment.source_choices h actions menu left right lm rm matching)
  rintro r ⟨leftOk,rightOk,same,leftDomain,rightDomain,menus,observations⟩
  exact ⟨leftOk,rightOk,fun log => future same leftDomain rightDomain log⟩


/-- The original all-source future guarantee remains valid for every original
    monochrome deck composition and every prior runtime history. -/
theorem payment_futures_monochrome (seed : U64) (decks : Array cards.Deck 2#usize)
    (mono : ∀ p : Fin 2, DeploymentInvariant.Monochrome (OpeningRound.get decks p))
    (past : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g past) ⦃ g =>
      ∀ (actions : alloc.vec.Vec Action), Game.legal_actions g = .ok actions →
        ∀ left right, Action.ActivateMana left ∈ actions.val → Action.ActivateMana right ∈ actions.val →
          (do let a ← Game.apply g g.actor (.ActivateMana left)
              let b ← Game.apply g g.actor (.ActivateMana right)
              .ok (a,b)) ⦃ r => r.1.1 = .Ok () ∧ r.2.1 = .Ok () ∧
                ∀ futureLog, FutureEquivalent r.1.2 r.2.2 futureLog ⦄ ⦄ := by
  apply WP.spec_mono (WP.spec_and (payment_futures seed decks (fun p => (mono (OpeningTransition.actorFin p)).2.2) past)
    (ManaDeployment.initialized_monochrome seed decks mono past))
  rintro g ⟨futures,matching⟩ actions menu left right lm rm
  exact futures actions menu left right lm rm (matching left right)

#print axioms payment_futures
#print axioms payment_futures_monochrome
end ManaBisim
