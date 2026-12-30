import SharedAssignmentProgress
import SharedGlobalProgressHelpers
import SharedGlobalDamage

open Aeneas Aeneas.Std mtg_engine
namespace SharedAllocationRank
open SharedGameRank SharedGlobal
noncomputable section

theorem assigned_bound (decks : Fin 2 → cards.Deck) (g : Game) (h : Live decks g)
    (live : g.outcome = none) (point : g.priority_point = none) : SharedDamageStage.assigned g ≤ 9840 := by
  have ready := SharedDamageReadiness.ready (playerDecks decks) g h.state h.combat live h.flow.positive point h.allocations
  have entries := SharedCombatAdvance.assigned_bound g ready
  have sumBound (xs : List Combat)
      (bounded : ∀ c ∈ xs, c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 41) :
      (xs.map (fun c => c.assigned_player.val + CombatAllocation.total c.assigned.val)).sum ≤ xs.length * 41 := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      have head := bounded c (by simp)
      have tail := ih (fun d hd => bounded d (by simp [hd]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have bound := sumBound g.combat.val (fun c hc => (entries c hc).2)
  have length := ready.combats
  simp only [alloc.vec.Vec.length] at length
  unfold SharedDamageStage.assigned
  omega

theorem changed (decks : Fin 2 → cards.Deck) (g r : Game) (after : Live decks r)
    (phase : g.phase = .Damage) (point : g.priority_point = none) (live : r.outcome = none)
    (h : SharedDamageStage.Changed g r) : rank r < rank g := by
  rcases h with ⟨same,increment⟩ | advance | over
  · have fields := same
    simp only [SharedPriorityShape.Same,SharedPriorityShape.shape,Prod.mk.injEq] at fields
    have afterPhase : r.phase = .Damage := fields.2.1.trans phase
    have afterPoint : r.priority_point = none := fields.2.2.1.trans point
    have bound := assigned_bound decks r after live afterPoint
    apply SharedGlobalProgressHelpers.same g r same
    have beforePriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
    have afterPriority : ¬ InteractionInvariant.HasPriority r := by simp [InteractionInvariant.HasPriority,afterPoint,afterPhase]
    simp only [decision,beforePriority,afterPriority,↓reduceIte,phase,afterPhase]
    unfold SharedDamageStage.assigned at bound increment
    omega
  · exact SharedGlobalProgressHelpers.advances decks g r after live advance
  · exact False.elim (over live)

@[step] theorem blocker (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker blocker : U8) (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Assign attacker blocker ∈ actions.val) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalDamage.blocker decks g before live phase point attacker blocker actions menu member)
    (SharedAssignmentProgress.blocker (playerDecks decks) g before.state before.combat before.flow
      before.allocations live before.flow.positive point phase before.flow.snapshot
      (before.flow.stack noPriority) (before.flow.mana noPriority)
      (before.flow.compatible.closed point (Or.inr (Or.inr (Or.inl phase))))
      (before.flow.activeActor point (Or.inr (Or.inl phase))) attacker blocker actions menu member))
  exact fun r h alive => changed decks g r.2 (h.1.2 alive) phase point alive h.2.2

@[step] theorem player (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker : U8) (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.AssignPlayer attacker ∈ actions.val) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalDamage.player decks g before live phase point attacker actions menu member)
    (SharedAssignmentProgress.player (playerDecks decks) g before.state before.combat before.flow
      before.allocations live before.flow.positive point phase before.flow.snapshot
      (before.flow.stack noPriority) (before.flow.mana noPriority)
      (before.flow.compatible.closed point (Or.inr (Or.inr (Or.inl phase))))
      (before.flow.activeActor point (Or.inr (Or.inl phase))) attacker actions menu member))
  exact fun r h alive => changed decks g r.2 (h.1.2 alive) phase point alive h.2.2

#print axioms assigned_bound
#print axioms changed
#print axioms blocker
#print axioms player
end
end SharedAllocationRank
