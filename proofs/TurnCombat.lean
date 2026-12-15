import TurnFrames

open Aeneas Aeneas.Std mtg_engine
namespace TurnCombat
open TurnPreserve TurnFrames DeploymentAPI CombatAPI

theorem attack {decks g} (h : Inv decks g) (hp : g.phase = .Attack) (ho : g.outcome = none)
    (id : U8) (hm : Action.Attack id ∈ attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (CombatInvariant.attack_valid h.toInv hp ho id hm)
    (CombatAPI.attack g (CombatInvariant.attack_domain h.toInv hp ho) id (CombatInvariant.combat_bound h.toInv) hm))
  rintro ⟨result,r⟩ ⟨⟨hok,hi⟩,⟨_,n,p,board,combat,_,_,_,_,_,rfl⟩⟩
  exact ⟨hok,hi,frame_budget h.draws ho (attack_frame g board combat)⟩

theorem finish_attacks {decks g} (h : Inv decks g) (hp : g.phase = .Attack) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (CombatInvariant.finish_attacks_valid h.toInv hp ho)
    (CombatAPI.finish_attacks g (CombatInvariant.attack_domain h.toInv hp ho)))
  rintro ⟨result,r⟩ ⟨⟨hok,hi⟩,⟨_,rfl⟩⟩
  refine ⟨hok,hi,?_⟩
  split_ifs <;> exact h.draws

theorem block {decks g} (h : Inv decks g) (hp : g.phase = .Block) (ho : g.outcome = none)
    (blocker attacker : U8) (hm : Action.Block blocker attacker ∈ blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (CombatInvariant.block_valid h.toInv hp ho blocker attacker hm)
    (CombatAPI.block g (CombatInvariant.block_domain h.toInv hp ho) blocker attacker hm))
  rintro ⟨result,r⟩ ⟨⟨hok,hi⟩,⟨_,n,c,blockers,assigned,combat,_,_,_,_,_,_,rfl⟩⟩
  exact ⟨hok,hi,h.draws⟩

theorem finish_blocks {decks g} (h : Inv decks g) (hp : g.phase = .Block) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (CombatInvariant.finish_blocks_valid h.toInv hp ho)
    (AdvancedFinish.finish_blocks h.toInv hp ho))
  rintro ⟨result,r⟩ ⟨⟨hok,hi⟩,⟨_,initial,_,hf,he,_⟩⟩
  have hframe := advance_frame he
  rw [hf] at hframe
  exact ⟨hok,hi,frame_budget h.draws ho hframe⟩

theorem assign {decks g} (h : Inv decks g) (hp : g.phase = .Damage) (ho : g.outcome = none)
    (attacker blocker : U8) (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (AdvancedAssignBlocker.assign h.toInv hp ho attacker blocker actions hm ha)
  rintro ⟨result,r⟩ ⟨hok,hi,i,k,c,v,_,_,_,_,_,he⟩
  exact ⟨hok,hi,frame_budget h.draws ho (assign_frame he)⟩

theorem assign_player {decks g} (h : Inv decks g) (hp : g.phase = .Damage) (ho : g.outcome = none)
    (attacker : U8) (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (AdvancedAssignPlayer.assign h.toInv hp ho attacker actions hm ha)
  rintro ⟨result,r⟩ ⟨hok,hi,i,c,v,_,_,_,_,he⟩
  exact ⟨hok,hi,frame_budget h.draws ho (assign_frame he)⟩

end TurnCombat
