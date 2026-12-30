import ActivatedTurnDomain
import ActivatedEndStep
import TurnAPI

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDiscard
set_option maxHeartbeats 800000
open OpeningTransition OpeningActions InteractionActivation InteractionInventory InteractionDiscard

theorem transfer (g : Game) (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length)
    (hand graveyard : alloc.vec.Vec cards.Card)
    (hh : hand.val = (InteractionActivation.seat g).hand.val.eraseIdx i.val)
    (hg : graveyard.val = (InteractionActivation.seat g).graveyard.val ++ [(InteractionActivation.seat g).hand.val[i.val]!])
    (p : Player) : (ActivatedInventory.inventory (discarded g hand graveyard) p).Perm (ActivatedInventory.inventory g p) := by
  have hg' : graveyard.val = (InteractionActivation.seat g).graveyard.val ++ [(InteractionActivation.seat g).hand.val[i.val]'hi] := by
    have index : i.val < (InteractionActivation.seat g).hand.val.length := hi
    simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem index,Option.getD_some] using hg
  have move := (move_to_tail (InteractionActivation.seat g).hand.val ((InteractionActivation.seat g).library.val ++ (InteractionActivation.seat g).graveyard.val) i.val hi).append_right
    ((InteractionActivation.seat g).board.val.map Permanent.card ++ ActivatedInventory.stackCards g.stack.val g.actor)
  cases ha : g.actor <;> cases p
  all_goals simp [ActivatedInventory.inventory, seatCards, discarded, hh, hg', InteractionActivation.seat, actorIndex, ha,
    TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.append_assoc,
    List.getElem?_eq_getElem hi] at move ⊢
  all_goals exact move

theorem moved (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (live : g.outcome = none)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length)
    (hand graveyard : alloc.vec.Vec cards.Card)
    (hh : hand.val = (InteractionActivation.seat g).hand.val.eraseIdx i.val)
    (hg : graveyard.val = (InteractionActivation.seat g).graveyard.val ++ [(InteractionActivation.seat g).hand.val[i.val]!]) :
    ActivatedTurnDomain.Domain decks (discarded g hand graveyard) := by
  let r := discarded g hand graveyard
  have inventory : ActivatedInventory.Conserved decks r := fun p =>
    (transfer g i hi hand graveyard hh hg p).trans (domain.state.core.structural.inventory p)
  have boards : ∀ j : Fin 2, r.seats.val[j.val].board = g.seats.val[j.val].board := by
    intro j
    fin_cases j <;> cases actor : g.actor <;> simp [r,discarded,InteractionActivation.seat,actorIndex,actor,Array.set_val_eq]
  have b0 := boards 0
  have b1 := boards 1
  change r.seats.val[0].board = g.seats.val[0].board at b0
  change r.seats.val[1].board = g.seats.val[1].board at b1
  have bb0 : r.seats[0].board = g.seats[0].board := b0
  have bb1 : r.seats[1].board = g.seats[1].board := b1
  have ids : InteractionIdentity.ids r = InteractionIdentity.ids g := by
    simp only [InteractionIdentity.ids,bb0,bb1]
  have objects : SpellResource.objects r = SpellResource.objects g := by
    simp only [SpellResource.objects,b0,b1]
  have credit : SpellResource.graveCredit g ≤ SpellResource.graveCredit r := by
    cases actor : g.actor <;>
      simp [r,discarded,InteractionActivation.seat,actorIndex,actor,Array.set_val_eq,SpellResource.graveCredit,SpellResource.credits,hg] <;> omega
  change ActivatedTurnDomain.Domain decks r
  refine ⟨⟨⟨⟨inventory,?_,?_,domain.state.core.structural.payload,
    ⟨domain.state.core.structural.protocol.active,fun hp => domain.state.core.structural.protocol.owner hp⟩,domain.state.core.structural.triggers_empty,domain.state.core.structural.legacy⟩,?_,?_,?_,
    DeploymentPlain.boards_eq domain.state.core.plain boards⟩,⟨domain.state.geometry.combat,domain.state.geometry.blockers⟩⟩,?_⟩
  · exact ⟨by simpa only [ids,show r.next_id = g.next_id from rfl] using domain.state.core.structural.identities.below,
      by simpa only [ids] using domain.state.core.structural.identities.unique⟩
  · have old := domain.state.core.structural.allocation
    have length := congrArg List.length hg
    simp only [List.length_append,List.length_cons,List.length_nil] at length
    cases actor : g.actor <;>
      simp [InteractionObjectBudget.Budget,InteractionObjectBudget.used,r,discarded,InteractionActivation.seat,actorIndex,actor,Array.set_val_eq,alloc.vec.Vec.length] at old length ⊢ <;> omega
  · intro j
    simpa only [boards j] using domain.state.core.bounds j
  · exact ActivatedPotential.reset decks r inventory empty mana
  · exact ⟨by simpa only [objects] using domain.state.core.resource.nonnegative,
      le_trans (by simpa only [SpellResource.power,objects] using domain.state.core.resource.power) (Int.ofNat_le.mpr credit),
      le_trans (by simpa only [SpellResource.toughness,objects] using domain.state.core.resource.toughness) (Int.ofNat_le.mpr credit)⟩
  · apply ActivatedLibraryFrames.clock g r domain.clock live
    refine ⟨rfl,rfl,?_⟩
    intro j
    fin_cases j <;> cases actor : g.actor <;> simp [r,discarded,InteractionActivation.seat,actorIndex,actor,Array.set_val_eq]

@[step] theorem applies (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ ActivatedTurnDomain.Domain decks r.2 ⦄ := by
  have boards : ∀ p, (TurnCleanup.seatAt g p).board.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total decks g domain.state.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40
    omega
  have hands : ∀ p, (TurnCleanup.seatAt g p).hand.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total decks g domain.state.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).hand.length ≤ 40
    omega
  have libraries : ∀ p, (TurnCleanup.seatAt g p).library.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total decks g domain.state.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).library.length ≤ 40
    omega
  have grave : (DeploymentAPI.seat g).graveyard.length ≤ 40 := by
    have total := ActivatedInventory.seat_total decks g domain.state.core.structural.inventory g.actor
    cases actor : g.actor <;>
      simp [DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,TwoDeck.atPlayer,TwoDeck.player,actor,alloc.vec.Vec.length] at total ⊢ <;> omega
  have selected : i.val < (DeploymentAPI.seat g).hand.length := by
    cases actor : g.actor <;>
      simpa [DeploymentAPI.seat,InteractionActivation.seat,OpeningRound.get,actorFin,actorIndex,actor] using hi
  apply WP.spec_mono (TurnAPI.discard g phase point live boards hands libraries grave
    (ActivatedDrawClock.turn_bound g domain.clock live) domain.state.core.structural.triggers_empty i selected)
  rintro r ⟨ok,hand,graveyard,hh,hg,effect⟩
  have seats : DeploymentAPI.seat g = InteractionActivation.seat g := by
    cases actor : g.actor <;> simp [DeploymentAPI.seat,InteractionActivation.seat,OpeningRound.get,actorFin,actorIndex,actor]
  rw [seats] at hh hg
  have after := moved decks g domain live empty mana i hi hand graveyard hh hg
  have converted : InteractionCleanup.Effect (discarded g hand graveyard) r.2 := by
    simpa only [TurnAPI.discarded,discarded,seats] using effect
  exact ⟨ok,ActivatedCleanup.preserves decks _ r.2 after.state empty mana converted,
    ActivatedEndStep.cleanup_clock _ r.2 after.clock live (by simp [discarded,point]) converted⟩

#print axioms transfer
#print axioms moved
#print axioms applies
end ActivatedDiscard
