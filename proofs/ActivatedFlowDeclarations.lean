import ActivatedFlowWindows

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFlowDeclarations
open ActivatedFlow ActivatedFlowWindows

@[step] theorem attack (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = none)
    (id : U8) (member : Action.Attack id ∈ CombatAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.attack g
    (ActivatedAttack.attack_domain decks g domain.live.combat.turn live phase point)
    id domain.live.combat.turn.state.geometry.combat member)
  rintro r ⟨ok,index,p,board,combat,_,_,_,_,_,state⟩
  rw [state]
  refine ⟨ok,⟨valid.compatible.window,valid.compatible.closed⟩,valid.positive,?_,
    valid.stack,valid.mana,valid.activeActor,valid.blockActor,valid.snapshot⟩
  simp [Quiet,phase]

@[step] theorem block (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (blocker attacker : U8) (member : Action.Block blocker attacker ∈ CombatAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.block g
    (ActivatedBlock.block_domain decks g domain.live.combat.turn domain.live.combat.combat live phase point)
    blocker attacker member)
  rintro r ⟨ok,index,c,blocks,assigned,combat,_,_,_,_,_,_,state⟩
  rw [state]
  refine ⟨ok,⟨valid.compatible.window,valid.compatible.closed⟩,valid.positive,?_,
    valid.stack,valid.mana,valid.activeActor,valid.blockActor,valid.snapshot⟩
  simp [Quiet,phase]

@[step] theorem attacks_done (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.finish_attacks g
    (ActivatedAttack.attack_domain decks g domain.live.combat.turn live phase point))
  rintro r ⟨ok,state⟩
  rw [state]
  refine ⟨ok,?_⟩
  apply priority_valid
  · simp [InteractionInvariant.HasPriority]
  · simp [InteractionControl.Window,phase]
  · exact valid.positive
  · simp [Quiet,phase]
  · exact valid.snapshot

@[step] theorem blocks_done (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.finish_blocks g
    (ActivatedBlock.block_domain decks g domain.live.combat.turn domain.live.combat.combat live phase point))
  rintro r ⟨ok,state⟩
  rw [state]
  refine ⟨ok,?_⟩
  apply priority_valid
  · simp [InteractionInvariant.HasPriority]
  · simp [InteractionControl.Window,phase]
  · exact valid.positive
  · simp [Quiet,phase]
  · exact valid.snapshot

#print axioms attack
#print axioms block
#print axioms attacks_done
#print axioms blocks_done
end ActivatedFlowDeclarations
