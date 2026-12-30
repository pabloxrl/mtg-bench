import InteractionResourceWindows
import ActivatedResolveFrames
import InteractionTiming
import ActivatedStackHistory

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResourceQuiet
open InteractionResourceBoundary

/-- Cleanup is reached only after end-step pool expiration. This additional
history condition is initialized and preserved, rather than assumed at untap. -/
def Quiet (g : Game) : Prop := g.phase = .Cleanup → Empty g

theorem cleanup {g r} (q : Quiet g) (h : TurnCleanup.Effect g r) : Quiet r := by
  unfold TurnCleanup.Effect InteractionCleanup.Effect at h
  split at h
  · rw [h]; exact q
  · obtain ⟨s0,s1,next,turn,cleared0,cleared1,readied,number,rfl⟩ := h
    intro impossible
    cases impossible

theorem combat_phase {g r} (h : AdvancedResolve.Effect g r) : r.phase = g.phase := by
  obtain ⟨ledger,al,dl,m0,m1,out0,out1,a,b,c,d,e,f,j,frame⟩ := h
  have projected := congrArg Game.phase frame
  exact projected

theorem advanced {g r} (q : Quiet g) (h : AdvancedAdvance.Transition g r) : Quiet r := by
  have mana := advanced_mana h
  intro phase p
  have original : g.phase = .Cleanup := by
    cases h with
    | pending => exact phase
    | terminal resolved hn effect over => cases phase
    | normal resolved pruned hn effect live normal frame retained =>
      change pruned.phase = .Cleanup at phase
      have same := congrArg Game.phase frame
      change pruned.phase = resolved.phase at same
      exact (combat_phase effect).symm.trans (same.symm.trans phase)
    | early resolved pruned hn effect live first frame retained =>
      change pruned.phase = .Cleanup at phase
      have same := congrArg Game.phase frame
      change pruned.phase = resolved.phase at same
      exact (combat_phase effect).symm.trans (same.symm.trans phase)
  unfold InteractionResources.pool
  rw [mana]
  exact q original p

theorem resolved_phase {g r} (h : ActivatedPassEffect.Resolved g r) : r.phase = g.phase := by
  obtain ⟨rest,spell,result,stack,resolution,frame⟩ := h
  have same := ActivatedResolveFrames.effect _ _ spell resolution
  have phase : result.phase = g.phase := by
    simp only [ActivatedResolveFrames.shape,Prod.mk.injEq] at same
    tauto
  rw [frame]
  exact phase

theorem boundary_empty {g r} (h : ActivatedPassEffect.Boundary g r) : Empty r := by
  by_cases end_step : g.priority_point = some .EndStep
  · obtain ⟨pool,zero,cleanup⟩ := h
    simp only [ActivatedBoundaryEffect.Effect,ActivatedWindowFrames.cleared,end_step] at cleanup
    exact InteractionResourceWindows.empty_of_mana pool zero (cleanup_mana cleanup)
  · exact (InteractionResourceWindows.ordinary end_step h).2

theorem pass {g r} (not_cleanup : g.phase ≠ .Cleanup)
    (h : ActivatedPassEffect.Effect g r) : Quiet r := by
  unfold ActivatedPassEffect.Effect at h
  split at h
  · split at h
    · exact fun _ => boundary_empty h
    · intro phase
      exact False.elim (not_cleanup ((resolved_phase h).symm.trans phase))
  · rw [h]
    intro impossible
    exact False.elim (not_cleanup impossible)

theorem opening (g : Game) : Quiet (Mulligan.advanceGame g) := by
  unfold Mulligan.advanceGame
  split_ifs <;> intro impossible <;> cases impossible

@[step] theorem preserves {decks g} (domain : InterfaceSafety.Domain decks g) (q : Quiet g)
    (actor : Player) (action : Action) :
    Game.apply g actor action ⦃ r => Quiet r.2 ⦄ := by
  apply WP.spec_mono (Composition.step_refines domain actor action)
  intro r step
  cases result : r.1 with
  | Err error => rw [step.1.2.1 error result]; exact q
  | Ok unit =>
    cases unit
    have effect := step.1.2.2 result
    obtain ⟨live,owner,actions,menu,member⟩ := step.1.1.mp result
    have priority (choice : InteractionTiming.IndexedPriority action) : g.phase ≠ .Cleanup :=
      (InteractionControl.priority_phase (domain live).flow.compatible.window
        (InteractionTiming.choice_priority choice menu member)).2.2
    cases action with
    | PlaceTrigger _ _ | RemoveUnplaceableTrigger _ => exact False.elim effect
    | CastPaid i payment =>
      have no := priority trivial
      obtain ⟨hand,stack,next,a,b,c,d,frame⟩ := effect
      rw [frame]
      exact fun phase => False.elim (no phase)
    | CastTargeted i payment targets =>
      have no := priority trivial
      obtain ⟨hand,stack,next,a,b,c,d,frame⟩ := effect
      rw [frame]
      exact fun phase => False.elim (no phase)
    | Activate id payment targets =>
      have no := priority trivial
      obtain ⟨p,ability,paid,index,stack,_,_,_,_,_,_,_,frame⟩ := effect
      rw [frame]
      exact fun phase => False.elim (no phase)
    | ActivateMana id =>
      have no := priority trivial
      obtain ⟨n,p,next,a,b,c,d,frame⟩ := effect
      rw [frame]
      exact fun phase => False.elim (no phase)
    | PlayLand i =>
      have no := priority trivial
      obtain ⟨a,b,hand,board,next,c,d,e,frame⟩ := effect
      rw [frame]
      exact fun phase => False.elim (no phase)
    | Pass => exact pass (priority trivial) effect
    | Concede => rw [effect]; exact q
    | Keep | Mulligan =>
      have declared := effect.1
      unfold OpeningTransition.DeclarationEffect at declared
      dsimp only at declared
      split at declared
      · rw [declared]; exact q
      · obtain ⟨ss,rr,kk,mm,bb,resolved,frame⟩ := declared
        rw [frame]
        exact opening _
    | Bottom i =>
      obtain ⟨hand,library,bottom,a,b,c,frame⟩ := effect
      rw [frame]
      exact opening _
    | Attack id =>
      obtain ⟨n,p,board,combat,a,b,c,d,e,frame⟩ := effect
      rw [frame]
      exact q
    | Block blocker attacker =>
      obtain ⟨n,c,blockers,assigned,combat,a,b,d,e,f,j,frame⟩ := effect
      rw [frame]
      exact q
    | FinishAttacks | FinishBlocks => rw [effect]; exact q
    | Assign attacker blocker =>
      obtain ⟨i,k,c,v,a,b,d,e,f,transition⟩ := effect
      exact advanced (g := AdvancedAllocationDomain.allocate g i c (c.assigned.set k v) c.assigned_player) q transition
    | AssignPlayer attacker =>
      obtain ⟨i,c,v,a,b,d,e,transition⟩ := effect
      exact advanced (g := AdvancedAllocationDomain.allocate g i c c.assigned v) q transition
    | Discard i =>
      obtain ⟨hand,grave,a,b,transition⟩ := effect
      exact cleanup (g := TurnAPI.discarded g hand grave) q transition

theorem initial {seed decks g} (h : Composition.Initial seed decks g) : Quiet g := by
  intro phase
  have opening := h.2.1.2.2.1
  rw [opening] at phase
  cases phase

theorem history {decks g} (domain : InterfaceSafety.Domain decks g) (q : Quiet g)
    (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ r => InterfaceSafety.Domain decks r ∧ Quiet r ⦄ := by
  induction xs generalizing g with
  | nil =>
    simp only [InterfaceReplay.replay,WP.spec_ok]
    exact ⟨domain,q⟩
  | cons x xs ih =>
    obtain ⟨r,actual,step⟩ := InterfaceClone.returns (Composition.step_refines domain x.1 x.2)
    have quiet := preserves domain q x.1 x.2
    rw [actual,WP.spec_ok] at quiet
    simp only [InterfaceReplay.replay,actual,bind_ok]
    exact ih step.2 quiet

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ r => Quiet r ⦄ := by
  step with Composition.initial_refines seed decks legacy as ⟨g,init,domain⟩
  apply WP.spec_mono (history domain (initial init) xs)
  exact fun _ h => h.2

/-- Resource-history conditions include empty cleanup pools and ordinary
    nonland stack typing. Both are established by the actual constructor. -/
def Ready (g : Game) : Prop := Quiet g ∧ ActivatedStackTyping.Valid g

theorem initial_ready {seed decks g} (h : Composition.Initial seed decks g) : Ready g := by
  refine ⟨initial h,?_⟩
  have fields := h.2.1
  have empty : g.stack.val = [] := by unfold Composition.InitialFields at fields; tauto
  simp [ActivatedStackTyping.Valid,empty]

@[step] theorem preserves_ready {decks g} (domain : InterfaceSafety.Domain decks g) (ready : Ready g)
    (actor : Player) (action : Action) : Game.apply g actor action ⦃ r => Ready r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (preserves domain ready.1 actor action)
    (ActivatedStackHistory.applies decks g domain ready.2 actor action))
  exact fun _ h => ⟨h.1,h.2.2⟩

#print axioms initial_ready
#print axioms preserves_ready
#print axioms initialized
end InteractionResourceQuiet
