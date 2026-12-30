import SharedWindowShape

open Aeneas Aeneas.Std mtg_engine
namespace SharedGameRank
noncomputable section

/-- Declaration/allocation decisions use separate finite work counters. The
priority measure accounts for repeatable activations and new token objects. -/
def decision (g : Game) : Nat := by
  classical
  exact if InteractionInvariant.HasPriority g then SharedProgressRank.withPass g else
    match g.phase with
    | .Mulligan | .Bottom => 20 * (14 - (g.mulligans.val[0].val + g.mulligans.val[1].val)) +
        g.bottom.val[0].val + g.bottom.val[1].val +
        (if g.declarations.val[0].isNone then 1 else 0) + (if g.declarations.val[1].isNone then 1 else 0)
    | .Attack => 240 - g.combat.length
    | .Block => 57600 - (g.combat.val.map (fun c => c.blockers.length)).sum
    | .Damage => 9840 - (g.combat.val.map (fun c => c.assigned_player.val + CombatAllocation.total c.assigned.val)).sum
    | .Cleanup => (InteractionActivation.seat g).hand.length
    | .Main1 | .Main2 => 0

def rank (g : Game) : Nat := 60000 * SharedStageRank.outer g + decision g

theorem window_decision (g : Game) (priority : InteractionInvariant.HasPriority g) :
    decision g = SharedProgressRank.withPass g := by simp [decision,priority]

theorem outer_decreases (g r : Game) (next : SharedStageRank.outer r < SharedStageRank.outer g)
    (bounded : decision r < 60000) : rank r < rank g := by unfold rank; omega

theorem within (g r : Game) (same : SharedPriorityShape.Same g r)
    (priority : InteractionInvariant.HasPriority g)
    (decreased : SharedProgressRank.withPass r < SharedProgressRank.withPass g) : rank r < rank g := by
  have priorityAfter := SharedWindowShape.retains_priority g r same priority
  obtain ⟨turn,stage⟩ := SharedPriorityShape.stage g r same
  simp only [rank,SharedStageRank.outer,turn,stage,window_decision g priority,window_decision r priorityAfter]
  omega

@[step] theorem window (decks : Fin 2 → cards.Deck) (g : Game) (h : SharedGlobal.Live decks g)
    (live : g.outcome = none) (action : Action) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : action ∈ actions.val)
    (choice : SharedWindowHistory.Within g action) :
    Game.apply g g.actor action ⦃ r => rank r.2 < rank g ⦄ := by
  apply WP.spec_mono (SharedWindowShape.accepted decks g h live action actions menu member choice)
  exact fun r result => within g r.2 result.1 (SharedWindowShape.priority decks g h action choice) result.2.2

#print axioms window_decision
#print axioms outer_decreases
#print axioms within
#print axioms window
end
end SharedGameRank
