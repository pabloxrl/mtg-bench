import TurnFrames

open Aeneas Aeneas.Std mtg_engine
namespace TurnCombat
open TurnPreserve TurnFrames DeploymentAPI CombatAPI

theorem attack {decks g} (h : Inv decks g) (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none)
    (id : U8) (hm : Action.Attack id ∈ attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (CombatInvariant.attack_valid h.toInv hp point ho id hm)
    (CombatAPI.attack g (CombatInvariant.attack_domain h.toInv hp point ho) id (CombatInvariant.combat_bound h.toInv) hm))
  rintro ⟨result,r⟩ ⟨⟨hok,hi⟩,⟨_,n,p,board,combat,hn,hnp,_,hb,_,rfl⟩⟩
  refine ⟨hok,hi,frame_budget h.draws ho (attack_frame g board combat) (by simp [point]),?_⟩
  apply SpellBoardTypes.cards g _ h.permanents
  have cards : board.val.map (fun p => p.card.val) = (seat g).board.val.map (fun p => p.card.val) := by
    rw [hb,List.map_set]
    have read := (List.getElem?_eq_some_iff.mp hnp).2
    have hm : ((seat g).board.val.map (fun p => p.card.val))[n.val]'(by simpa using hn) = p.card.val := by simp [read]
    rw [← hm]
    exact List.set_getElem_self _
  intro j
  fin_cases j <;> cases actor : g.actor <;>
    simp [OpeningTransition.actorIndex,Array.set_val_eq,seat,OpeningRound.get,
      OpeningTransition.actorFin,actor] at cards ⊢
  all_goals simpa [cards]

theorem finish_attacks {decks g} (h : Inv decks g) (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (CombatInvariant.finish_attacks_valid h.toInv hp point ho)
    (CombatAPI.finish_attacks g (CombatInvariant.attack_domain h.toInv hp point ho)))
  rintro ⟨result,r⟩ ⟨⟨hok,hi⟩,⟨_,rfl⟩⟩
  refine ⟨hok,hi,?_,SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  simpa [TurnState.DrawBudget,TwoDeck.abstract,TwoDeck.priorityPoint,point] using h.draws

theorem block {decks g} (h : Inv decks g) (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none)
    (blocker attacker : U8) (hm : Action.Block blocker attacker ∈ blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (CombatInvariant.block_valid h.toInv hp point ho blocker attacker hm)
    (CombatAPI.block g (CombatInvariant.block_domain h.toInv hp point ho) blocker attacker hm))
  rintro ⟨result,r⟩ ⟨⟨hok,hi⟩,⟨_,n,c,blockers,assigned,combat,_,_,_,_,_,_,rfl⟩⟩
  exact ⟨hok,hi,h.draws,SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩

theorem finish_blocks {decks g} (h : Inv decks g) (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (CombatInvariant.finish_blocks_valid h.toInv hp point ho)
    (CombatAPI.finish_blocks g (CombatInvariant.block_domain h.toInv hp point ho)))
  rintro ⟨result,r⟩ ⟨⟨ok,valid⟩,_,rfl⟩
  refine ⟨ok,valid,?_,SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  simpa [TurnState.DrawBudget,TwoDeck.abstract,TwoDeck.priorityPoint,point] using h.draws

theorem assign {decks g} (h : Inv decks g) (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none)
    (attacker blocker : U8) (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (AdvancedAssignBlocker.assign h.toInv hp point holder ho attacker blocker actions hm ha)
  rintro ⟨result,r⟩ ⟨hok,hi,i,k,c,v,_,_,_,_,_,he⟩
  exact ⟨hok,hi,frame_budget h.draws ho (assign_frame he) (by simp [point]),
    SpellBoardCombat.advance (g := AdvancedAllocationDomain.allocate g i c (c.assigned.set k v) c.assigned_player)
      (SpellBoardTypes.seats_eq _ _ h.permanents rfl) he⟩

theorem assign_player {decks g} (h : Inv decks g) (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none)
    (attacker : U8) (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (AdvancedAssignPlayer.assign h.toInv hp point holder ho attacker actions hm ha)
  rintro ⟨result,r⟩ ⟨hok,hi,i,c,v,_,_,_,_,he⟩
  exact ⟨hok,hi,frame_budget h.draws ho (assign_frame he) (by simp [point]),
    SpellBoardCombat.advance (g := AdvancedAllocationDomain.allocate g i c c.assigned v)
      (SpellBoardTypes.seats_eq _ _ h.permanents rfl) he⟩

end TurnCombat
