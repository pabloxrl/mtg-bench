import ActivatedLiveDomain
import ActivatedBlock

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedLiveDeclarations
open OpeningTransition DeploymentAPI

@[step] theorem attack (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = none)
    (actor : g.actor = g.active) (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (id : U8) (member : Action.Attack id ∈ CombatAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ ActivatedLiveDomain.Domain decks r.2 ⦄ := by
  have life : Game.apply g g.actor (.Attack id) ⦃ r => ActivatedLifeClock.Bounded r.2 ⦄ := by
    apply WP.spec_mono (CombatAPI.attack g
      (ActivatedAttack.attack_domain decks g domain.combat.turn live phase point) id
      domain.combat.turn.state.geometry.combat member)
    rintro r ⟨_,index,p,board,cs,_,_,_,_,_,state⟩
    rw [state]
    apply ActivatedLifeClock.retained g {g with seats := g.seats.set (actorIndex g.actor) {seat g with board}, combat := cs} domain.life live rfl rfl rfl rfl rfl
    intro i
    fin_cases i <;> cases act : g.actor <;>
      simp [seat,actorIndex,actorFin,OpeningRound.get,act,Array.set_val_eq]
  apply WP.spec_mono (WP.spec_and
    (WP.spec_and
      (ActivatedAttack.applies decks g domain.combat.turn domain.combat.combat live phase point empty mana id member)
      (ActivatedAttack.membership decks g domain.combat.turn domain.combat.combat live phase point actor id member)) life)
  exact fun _ h => ⟨h.1.1.1,⟨h.1.1.2,h.1.2.2⟩,h.2⟩

@[step] theorem block (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (actor : g.actor = Foundation.other g.active) (blocker attacker : U8)
    (member : Action.Block blocker attacker ∈ CombatAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ ActivatedLiveDomain.Domain decks r.2 ⦄ := by
  have life : Game.apply g g.actor (.Block blocker attacker) ⦃ r => ActivatedLifeClock.Bounded r.2 ⦄ := by
    apply WP.spec_mono (CombatAPI.block g
      (ActivatedBlock.block_domain decks g domain.combat.turn domain.combat.combat live phase point) blocker attacker member)
    rintro r ⟨_,index,c,blocks,assigned,cs,_,_,_,_,_,_,state⟩
    rw [state]
    exact ActivatedLifeClock.retained g _ domain.life live rfl rfl rfl rfl rfl (fun _ => le_refl _)
  apply WP.spec_mono (WP.spec_and
    (WP.spec_and
      (ActivatedBlock.applies decks g domain.combat.turn domain.combat.combat live phase point blocker attacker member)
      (ActivatedBlock.membership decks g domain.combat.turn domain.combat.combat live phase point actor blocker attacker member)) life)
  exact fun _ h => ⟨h.1.1.1,⟨h.1.1.2,h.1.2.2⟩,h.2⟩

#print axioms attack
#print axioms block
end ActivatedLiveDeclarations
