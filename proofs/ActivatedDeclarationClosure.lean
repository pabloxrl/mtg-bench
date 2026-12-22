import ActivatedDamageClosure

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDeclarationClosure
open OpeningTransition DeploymentAPI

theorem tapped (g : Game) (tight : ActivatedTightDamage.Tight g) (index : Usize)
    (p : Permanent) (selected : (seat g).board.val[index.val]? = some p)
    (board : alloc.vec.Vec Permanent) (tap : Bool)
    (changed : board.val = (seat g).board.val.set index.val {p with tapped := tap})
    (combat : alloc.vec.Vec Combat) :
    ActivatedTightDamage.Tight {g with seats := g.seats.set (actorIndex g.actor) {seat g with board},combat} := by
  have old : ∀ q ∈ (seat g).board.val, q.damage.val ≤ 24 := by
    cases act : g.actor
    · simpa [seat,actorFin,actorIndex,act,OpeningRound.get] using tight 0
    · simpa [seat,actorFin,actorIndex,act,OpeningRound.get] using tight 1
  have updated : ∀ q ∈ board.val, q.damage.val ≤ 24 := by
    intro q hq
    rw [changed] at hq
    rcases List.mem_or_eq_of_mem_set hq with prior | new
    · exact old q prior
    · rw [new]
      exact old p (List.mem_of_getElem? selected)
  intro i
  fin_cases i <;> cases act : g.actor <;>
    simp only [actorIndex,Array.set_val_eq,List.getElem_set] <;> simp
  · exact updated
  · exact tight 0
  · exact tight 1
  · exact updated

@[step] theorem attack (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = none)
    (actor : g.actor = g.active) (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (id : U8) (member : Action.Attack id ∈ CombatAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedLiveDeclarations.attack decks g domain.state.live live phase point actor empty mana id member)
    (CombatAPI.attack g (ActivatedAttack.attack_domain decks g domain.state.live.combat.turn live phase point)
      id domain.state.live.combat.turn.state.geometry.combat member))
  rintro r ⟨⟨ok,valid⟩,_,index,p,board,cs,_,selected,_,hboard,hcs,state⟩
  refine ⟨ok,⟨valid,?_⟩,?_⟩
  · rw [state]
    exact tapped g domain.state.tight index p selected board _ hboard cs
  · apply ActivatedAllocations.appended g r.2 domain.zero id
    rw [state]
    exact hcs

@[step] theorem block (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (actor : g.actor = Foundation.other g.active) (blocker attacker : U8)
    (member : Action.Block blocker attacker ∈ CombatAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedLiveDeclarations.block decks g domain.state.live live phase point actor blocker attacker member)
    (CombatAPI.block g (ActivatedBlock.block_domain decks g domain.state.live.combat.turn domain.state.live.combat.combat live phase point)
      blocker attacker member))
  rintro r ⟨⟨ok,valid⟩,_,index,c,blocks,assigned,cs,_,selected,_,_,amounts,hcs,state⟩
  refine ⟨ok,⟨valid,?_⟩,?_⟩
  · rw [state]
    exact domain.state.tight
  · intro entry member
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp member
    rw [state] at hraw
    change raw ∈ cs.val at hraw
    rw [hcs] at hraw
    rcases List.mem_or_eq_of_mem_set hraw with old | new
    · exact domain.zero _ (List.mem_map.mpr ⟨raw,old,rfl⟩)
    · have before := domain.zero _ (List.mem_map.mpr ⟨c,List.mem_of_getElem? selected,rfl⟩)
      simpa [new,TwoDeck.combat,amounts,List.map_append,List.sum_append] using before

@[step] theorem attacks_done (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = none)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedDeclarationWindows.attacks decks g domain.state.live live phase point empty mana)
    (CombatAPI.finish_attacks g (ActivatedAttack.attack_domain decks g domain.state.live.combat.turn live phase point)))
  rintro r ⟨⟨ok,valid⟩,_,state⟩
  refine ⟨ok,⟨valid,?_⟩,?_⟩
  · rw [state]; exact domain.state.tight
  · rw [state]; exact domain.zero

@[step] theorem blocks_done (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedDeclarationWindows.blocks decks g domain.state.live live phase point empty mana)
    (CombatAPI.finish_blocks g (ActivatedBlock.block_domain decks g domain.state.live.combat.turn domain.state.live.combat.combat live phase point)))
  rintro r ⟨⟨ok,valid⟩,_,state⟩
  refine ⟨ok,⟨valid,?_⟩,?_⟩
  · rw [state]; exact domain.state.tight
  · rw [state]; exact domain.zero

#print axioms attacks_done
#print axioms blocks_done
#print axioms tapped
#print axioms attack
#print axioms block
end ActivatedDeclarationClosure
