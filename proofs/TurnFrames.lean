import TurnOutcomes
import TurnDiscard
import AdvancedFrame
import SpellBoardCombat

open Aeneas Aeneas.Std mtg_engine
namespace TurnFrames
open TurnPreserve OpeningTransition DeploymentAPI

def Frame (g r : Game) : Prop := r.turn = g.turn ∧
  ∀ p, (TwoDeck.atPlayer r.seats p).library = (TwoDeck.atPlayer g.seats p).library

theorem budget_frame {s r : TwoDeck.State} (h : TurnState.DrawBudget s) (ho : s.outcome = none)
    (sum : (r.seats .one).library.length + (r.seats .two).library.length + r.turn =
      (s.seats .one).library.length + (s.seats .two).library.length + s.turn)
    (pending : s.priorityPoint = some .upkeep → r.priorityPoint = some .upkeep) :
    TurnState.DrawBudget r := by
  unfold TurnState.DrawBudget at h ⊢
  rw [ho] at h
  simp only [↓reduceIte] at h
  rw [sum]
  split_ifs at h ⊢ <;> simp_all <;> omega

theorem frame_budget {g r} (h : TurnState.DrawBudget (TwoDeck.abstract g))
    (ho : g.outcome = none) (hf : Frame g r)
    (pending : g.priority_point = some .Upkeep → r.priority_point = some .Upkeep) : TurnState.DrawBudget (TwoDeck.abstract r) := by
  obtain ⟨ht,hl⟩ := hf
  have hsum : ((TwoDeck.abstract r).seats .one).library.length +
      ((TwoDeck.abstract r).seats .two).library.length + (TwoDeck.abstract r).turn =
      ((TwoDeck.abstract g).seats .one).library.length +
      ((TwoDeck.abstract g).seats .two).library.length + (TwoDeck.abstract g).turn := by
    simp only [TwoDeck.abstract,TwoDeck.seat,List.length_map,ht,hl]
  have hnone : (TwoDeck.abstract g).outcome = none := by simp [TwoDeck.abstract,ho]
  have upkeep (g : Game) : (TwoDeck.abstract g).priorityPoint = some .upkeep ↔ g.priority_point = some .Upkeep := by
    cases point : g.priority_point with
    | none => simp [TwoDeck.abstract,point]
    | some window => cases window <;> simp [TwoDeck.abstract,point,TwoDeck.priorityPoint]
  exact budget_frame h hnone hsum (fun hp => (upkeep r).mpr (pending ((upkeep g).mp hp)))

theorem deployment_frame {g r i land ids} (he : DeploymentAPI.Effect g i land ids r) : Frame g r := by
  obtain ⟨rfl,rfl,hand,board,next,_,_,_,rfl⟩ := he
  refine ⟨rfl,?_⟩
  intro p
  cases p <;> cases ha : g.actor <;>
    simp [TwoDeck.atPlayer,seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq]

theorem attack_frame (g : Game) (board : alloc.vec.Vec Permanent) (combat : alloc.vec.Vec Combat) :
    Frame g {g with seats := g.seats.set (actorIndex g.actor) {seat g with board},combat} := by
  refine ⟨rfl,?_⟩
  intro p
  cases p <;> cases ha : g.actor <;>
    simp [TwoDeck.atPlayer,seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq]

theorem resolution_frame {g r} (he : AdvancedResolve.Effect g r) : Frame g r :=
  AdvancedFrame.resolution he

theorem advance_frame {g r} (he : AdvancedAdvance.Transition g r) : Frame g r :=
  AdvancedFrame.advance he

theorem assign_frame {g r i c xs face}
    (he : AdvancedAdvance.Transition (AdvancedAllocationDomain.allocate g i c xs face) r) : Frame g r :=
  AdvancedFrame.advance (g := AdvancedAllocationDomain.allocate g i c xs face) he

theorem cast_frame {g r i payment targets} (he : DeploymentAPI.CastEffect g i payment targets r) : Frame g r := by
  obtain ⟨hand,stack,next,_,_,_,rfl⟩ := he
  refine ⟨rfl,?_⟩
  intro p
  cases p <;> cases ha : g.actor <;>
    simp [TwoDeck.atPlayer,seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq]

theorem cast_permanents {g r i payment targets} (h : SpellBoardTypes.Valid g)
    (he : DeploymentAPI.CastEffect g i payment targets r) : SpellBoardTypes.Valid r := by
  obtain ⟨hand,stack,next,_,_,_,rfl⟩ := he
  apply SpellBoardTypes.cards g _ h
  intro i
  fin_cases i <;> cases ha : g.actor <;>
    simp [TwoDeck.atPlayer,seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq]

theorem land_permanents {g r i land ids} (h : SpellBoardTypes.Valid g)
    (fresh : TwoDeck.land (seat g).hand.val[i.val]!.val)
    (he : DeploymentAPI.Effect g i land ids r) : SpellBoardTypes.Valid r := by
  obtain ⟨rfl,rfl,hand,board,next,_,hb,_,rfl⟩ := he
  have added := SpellBoardTypes.allocated g g.actor {seat g with hand,board}
    (entry g (seat g).hand.val[i.val]!) h (Or.inl fresh)
    (by simpa only [DeploymentAPI.seat_at] using hb)
  exact SpellBoardTypes.seats_eq _ _ added rfl

/-- The extra draw bound accompanies the actual stack-casting effects. -/
theorem play_land {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none) (ho : g.outcome = none)
    (i : Usize) (hm : Action.PlayLand i ∈ DeploymentMenus.menu g) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (DeploymentInvariant.play_valid h.toInv hp point ho i hm)
  rintro ⟨result,r⟩ ⟨ok,valid,effect⟩
  have d := DeploymentInvariant.domain h.toInv hp point ho
  obtain ⟨timing,card,lookup,land,unused⟩ :=
    (DeploymentMenus.play_mem g i (by simpa using d.hand_bound) (DeploymentAPI.domain_membership g d)).mp hm
  have hc := d.hand_cards card (by simpa using List.mem_of_getElem? lookup)
  have selected : (seat g).hand.val[i.val]! = card := by
    simp only [List.getElem!_eq_getElem?_getD,activation_seat] at lookup ⊢
    rw [lookup]; rfl
  exact ⟨ok,valid,frame_budget h.draws ho (deployment_frame effect) (by simp [point]),
    land_permanents h.permanents (by rw [selected]; exact (InteractionLandMenu.land_iff card hc).mp land) effect⟩

theorem cast {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none) (ho : g.outcome = none)
    (i : Usize) (payment : interaction.ManaPool) (hm : Action.CastPaid i payment ∈ DeploymentMenus.menu g) :
    Game.apply g g.actor (.CastPaid i payment) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (DeploymentInvariant.cast_valid h.toInv hp point ho i payment hm)
  rintro ⟨result,r⟩ ⟨ok,valid,effect⟩
  exact ⟨ok,valid,frame_budget h.draws ho (cast_frame effect) (by simp [point]),cast_permanents h.permanents effect⟩

theorem targeted {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none) (ho : g.outcome = none)
    (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (hm : Action.CastTargeted i payment targets ∈ DeploymentMenus.menu g) :
    Game.apply g g.actor (.CastTargeted i payment targets) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (DeploymentInvariant.targeted_valid h.toInv hp point ho i payment targets hm)
  rintro ⟨result,r⟩ ⟨ok,valid,effect⟩
  exact ⟨ok,valid,frame_budget h.draws ho (cast_frame effect) (by simp [point]),cast_permanents h.permanents effect⟩

theorem concede {decks g} (h : Inv decks g) (ho : g.outcome = none) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (TurnOutcomes.concede h.toInv ho)
  rintro ⟨result,r⟩ ⟨hok,rfl⟩
  exact ⟨hok,TurnOutcomes.concession_valid h.toInv ho,
    frame_budget h.draws ho ⟨rfl,fun _ => rfl⟩ (fun hp => hp),SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩

end TurnFrames
