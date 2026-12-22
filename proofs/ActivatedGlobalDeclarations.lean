import ActivatedGlobalDamage

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalDeclarations
open ActivatedGlobal

theorem restored (decks : Fin 2 → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain (playerDecks decks) g) (flow : ActivatedFlow.Valid g)
    (closed : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom) : Live decks g := by
  refine ⟨domain.state,flow,ActivatedAllocations.bounds g domain.zero,fun _ => domain.zero,?_⟩
  intro opened
  rcases opened with m | b
  · exact False.elim (closed.1 m)
  · exact False.elim (closed.2 b)

@[step] theorem attack (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (id : U8) (member : Action.Attack id ∈ CombatAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  have before := response decks g h (Or.inl (by simp [phase]))
  apply WP.spec_mono (WP.spec_and
    (ActivatedDeclarationClosure.attack (playerDecks decks) g before live phase point
      (h.flow.activeActor point (Or.inl phase)) (h.flow.stack noPriority) (h.flow.mana noPriority) id member)
    (WP.spec_and
      (ActivatedFlowDeclarations.attack (playerDecks decks) g h.state h.flow live phase point id member)
      (CombatAPI.attack g (ActivatedAttack.attack_domain (playerDecks decks) g h.state.live.combat.turn live phase point)
        id h.state.live.combat.turn.state.geometry.combat member)))
  rintro r ⟨⟨ok,domain⟩,⟨_,flow⟩,_,index,p,board,combat,_,_,_,_,_,state⟩
  refine ⟨ok,fun _ => restored decks r.2 domain flow ?_⟩
  rw [state]
  simp [phase]

@[step] theorem block (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (blocker attacker : U8) (member : Action.Block blocker attacker ∈ CombatAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have before := response decks g h (Or.inl (by simp [phase]))
  apply WP.spec_mono (WP.spec_and
    (ActivatedDeclarationClosure.block (playerDecks decks) g before live phase point
      (h.flow.blockActor point phase) blocker attacker member)
    (WP.spec_and
      (ActivatedFlowDeclarations.block (playerDecks decks) g h.state h.flow live phase point blocker attacker member)
      (CombatAPI.block g (ActivatedBlock.block_domain (playerDecks decks) g h.state.live.combat.turn h.state.live.combat.combat live phase point)
        blocker attacker member)))
  rintro r ⟨⟨ok,domain⟩,⟨_,flow⟩,_,index,c,blocks,assigned,combat,_,_,_,_,_,_,state⟩
  refine ⟨ok,fun _ => restored decks r.2 domain flow ?_⟩
  rw [state]
  simp [phase]

@[step] theorem attacks_done (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  have before := response decks g h (Or.inl (by simp [phase]))
  apply WP.spec_mono (WP.spec_and
    (ActivatedDeclarationClosure.attacks_done (playerDecks decks) g before live phase point (h.flow.stack noPriority) (h.flow.mana noPriority))
    (WP.spec_and
      (ActivatedFlowDeclarations.attacks_done (playerDecks decks) g h.state h.flow live phase point)
      (CombatAPI.finish_attacks g (ActivatedAttack.attack_domain (playerDecks decks) g h.state.live.combat.turn live phase point))))
  rintro r ⟨⟨ok,domain⟩,⟨_,flow⟩,_,state⟩
  refine ⟨ok,fun _ => restored decks r.2 domain flow ?_⟩
  rw [state]
  simp [phase]

@[step] theorem blocks_done (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  have before := response decks g h (Or.inl (by simp [phase]))
  apply WP.spec_mono (WP.spec_and
    (ActivatedDeclarationClosure.blocks_done (playerDecks decks) g before live phase point (h.flow.stack noPriority) (h.flow.mana noPriority))
    (WP.spec_and
      (ActivatedFlowDeclarations.blocks_done (playerDecks decks) g h.state h.flow live phase point)
      (CombatAPI.finish_blocks g (ActivatedBlock.block_domain (playerDecks decks) g h.state.live.combat.turn h.state.live.combat.combat live phase point))))
  rintro r ⟨⟨ok,domain⟩,⟨_,flow⟩,_,state⟩
  refine ⟨ok,fun _ => restored decks r.2 domain flow ?_⟩
  rw [state]
  simp [phase]

#print axioms attack
#print axioms block
#print axioms attacks_done
#print axioms blocks_done
end ActivatedGlobalDeclarations
