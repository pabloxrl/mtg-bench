import ActivatedTurnDomain
import CombatAPI

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDeclarationFrame
open OpeningTransition InteractionActivation
set_option maxHeartbeats 800000

/-- Declaration tapping changes no physical card, identity, statistic or library.
    Geometry is supplied by the separate declaration membership proof. -/
theorem tapped (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (live : g.outcome = none)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (p : Permanent) (index : Usize) (tap : Bool) (combat : alloc.vec.Vec Combat)
    (selected : (seat g).board.val[index.val]? = some p)
    (bound : combat.length ≤ 40) (blocks : ∀ c ∈ combat.val, c.blockers.length ≤ 40) :
    ActivatedTurnDomain.Domain decks {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with board := (seat g).board.set index {p with tapped := tap}},combat} := by
  let r : Game := {g with
    seats := g.seats.set (actorIndex g.actor) {seat g with board := (seat g).board.set index {p with tapped := tap}},combat}
  change ActivatedTurnDomain.Domain decks r
  have cards := ActivatedInventory.paid_board (seat g).board index p tap selected
  have ids := ActivatedInventory.paid_identities (seat g).board index p tap selected
  have stats := ActivatedResourceFrames.paid_stats (seat g).board index p tap selected
  have member : p ∈ (seat g).board.val := List.mem_of_getElem? selected
  have inventory : ActivatedInventory.Conserved decks r := by
    intro player
    have same : ActivatedInventory.inventory r player = ActivatedInventory.inventory g player := by
      cases actor : g.actor <;> cases player <;>
        simp [ActivatedInventory.inventory,InteractionInventory.seatCards,r,seat,actorIndex,actor,
          TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,alloc.vec.Vec.set_val_eq] at cards ⊢
      all_goals rw [cards]
    rw [same]
    exact domain.state.core.structural.inventory player
  have identities : InteractionIdentity.ids r = InteractionIdentity.ids g := by
    have values := congrArg (List.map UScalar.val) ids
    cases actor : g.actor <;>
      simp [InteractionIdentity.ids,r,seat,actorIndex,actor,Array.set_val_eq,
        List.map_map,Function.comp_def,alloc.vec.Vec.set_val_eq] at values ⊢
    all_goals rw [values]
  have all : ∀ q ∈ (seat g).board.val, ActivatedBoardFrames.Bounds q := by
    cases actor : g.actor <;>
      simpa [seat,actorIndex,actorFin,actor] using domain.state.core.bounds (actorFin g.actor)
  have modified := ActivatedBoardFrames.paid_board (seat g).board index p tap
    ActivatedBoardFrames.Bounds ActivatedBoardFrames.bounds_stable all member
  refine ⟨⟨⟨⟨inventory,?_,?_,domain.state.core.structural.payload,
    ⟨domain.state.core.structural.protocol.active,fun hp => domain.state.core.structural.protocol.owner hp⟩,domain.state.core.structural.triggers_empty,domain.state.core.structural.legacy⟩,
    ?_,ActivatedPotential.reset decks r inventory empty mana,?_,?_⟩,bound,blocks⟩,?_⟩
  · exact ⟨by simpa only [identities,show r.next_id = g.next_id from rfl] using domain.state.core.structural.identities.below,
      by simpa only [identities] using domain.state.core.structural.identities.unique⟩
  · cases actor : g.actor <;>
      simpa [InteractionObjectBudget.Budget,InteractionObjectBudget.used,r,seat,actorIndex,actor,
        Array.set_val_eq,alloc.vec.Vec.set_val_eq] using domain.state.core.structural.allocation
  · intro j
    fin_cases j <;> cases actor : g.actor <;>
      simp [r,seat,actorIndex,actor,Array.set_val_eq] at modified ⊢
    all_goals first | exact modified | exact domain.state.core.bounds 0 | exact domain.state.core.bounds 1
  · apply SpellResourceAllocation.statistics_eq g r domain.state.core.resource
    · cases actor : g.actor <;>
        simp [SpellResource.objects,List.map_append,r,seat,actorIndex,actor,Array.set_val_eq,
          alloc.vec.Vec.set_val_eq] at stats ⊢
      all_goals rw [stats]
    · cases actor : g.actor <;> simp [SpellResource.graveCredit,r,seat,actorIndex,actor,Array.set_val_eq]
  · have here : ∀ q ∈ (seat g).board.val, q.token = none ∧ q.plus_one_counters.val ≤ 0 := by
      intro q hq
      cases actor : g.actor <;> simp [seat,actorIndex,actor] at hq
      · exact ⟨domain.state.core.plain.1 0 q hq,domain.state.core.plain.2 0 q hq⟩
      · exact ⟨domain.state.core.plain.1 1 q hq,domain.state.core.plain.2 1 q hq⟩
    have tapped := ActivatedBoardFrames.paid_board (seat g).board index p tap
      (fun q => q.token = none ∧ q.plus_one_counters.val ≤ 0) (by intros; assumption) here member
    have both : ∀ j : Fin 2, ∀ q ∈ r.seats.val[j.val].board.val,
        q.token = none ∧ q.plus_one_counters.val ≤ 0 := by
      intro j
      fin_cases j <;> cases actor : g.actor <;>
        simp [r,seat,actorIndex,actor,Array.set_val_eq] at tapped ⊢
      all_goals first | exact tapped | exact fun q hq => ⟨domain.state.core.plain.1 0 q hq,Nat.eq_zero_of_le_zero (domain.state.core.plain.2 0 q hq)⟩ | exact fun q hq => ⟨domain.state.core.plain.1 1 q hq,Nat.eq_zero_of_le_zero (domain.state.core.plain.2 1 q hq)⟩
    exact ⟨fun j q hq => (both j q hq).1,fun j q hq => (both j q hq).2⟩
  · apply ActivatedLibraryFrames.clock g r domain.clock live
    refine ⟨rfl,rfl,?_⟩
    intro j
    fin_cases j <;> cases actor : g.actor <;> simp [r,seat,actorIndex,actor,Array.set_val_eq]

#print axioms tapped
end ActivatedDeclarationFrame
