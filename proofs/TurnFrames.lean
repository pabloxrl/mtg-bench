import TurnOutcomes
import TurnDiscard

open Aeneas Aeneas.Std mtg_engine
namespace TurnFrames
open TurnPreserve OpeningTransition DeploymentAPI

def Frame (g r : Game) : Prop := r.turn = g.turn ∧
  ∀ p, (TwoDeck.atPlayer r.seats p).library = (TwoDeck.atPlayer g.seats p).library

theorem frame_budget {g r} (h : TurnState.DrawBudget (TwoDeck.abstract g))
    (ho : g.outcome = none) (hf : Frame g r) : TurnState.DrawBudget (TwoDeck.abstract r) := by
  obtain ⟨ht,hl⟩ := hf
  have hsum : ((TwoDeck.abstract r).seats .one).library.length +
      ((TwoDeck.abstract r).seats .two).library.length + (TwoDeck.abstract r).turn =
      ((TwoDeck.abstract g).seats .one).library.length +
      ((TwoDeck.abstract g).seats .two).library.length + (TwoDeck.abstract g).turn := by
    simp only [TwoDeck.abstract,TwoDeck.seat,List.length_map,ht,hl]
  have hnone : (TwoDeck.abstract g).outcome = none := by simp [TwoDeck.abstract,ho]
  unfold TurnState.DrawBudget at h ⊢
  rw [hnone] at h
  simp only [↓reduceIte] at h
  rw [hsum]
  split <;> omega

theorem deployment_frame {g r i land ids} (he : DeploymentAPI.Effect g i land ids r) : Frame g r := by
  obtain ⟨hand,board,next,_,_,_,rfl⟩ := he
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

theorem resolution_frame {g r} (he : CombatResolution.Effect g r) : Frame g r := by
  obtain ⟨damage,f,life,m0,m1,out0,out1,_,_,_,hm0,hm1,hk0,hk1,rfl⟩ := he
  refine ⟨rfl,?_⟩
  intro p
  cases p <;> cases ha : g.active <;>
    simp [TwoDeck.atPlayer,Array.set_val_eq,hk0.library,hk1.library,
      hm0.library,hm1.library,CombatResolution.hurtSeats,CombatSnapshot.seatAt,
      TwoDeck.player,actorIndex,Foundation.other,ha]

theorem advance_frame {g r} (he : CombatFinish.Advance g r) : Frame g r := by
  rcases he with ⟨_,he⟩ | ⟨_,_,rfl⟩
  · exact resolution_frame he
  · exact ⟨rfl,fun _ => rfl⟩

theorem assign_frame {g r a b} (he : CombatAssign.Effect g a b r) : Frame g r := by
  obtain ⟨i,k,c,v,_,_,_,_,_,_,he⟩ := he
  simpa only [Frame] using advance_frame he

/-- The extra draw bound accompanies the already checked production deployment
    effects; it is not assumed afresh after a cast or land play. -/
theorem play_land {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (i : Usize) (hi : i.val < (seat g).hand.length)
    (hl : (seat g).hand.val[i.val]!.val = 0 ∨ (seat g).hand.val[i.val]!.val = 7 ∨ (seat g).hand.val[i.val]!.val = 19)
    (hland : g.land_played = false) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (DeploymentInvariant.play_valid h.toInv hp ho i hi hl hland)
  rintro ⟨result,r⟩ ⟨hok,hi,he⟩
  exact ⟨hok,hi,frame_budget h.draws ho (deployment_frame he)⟩

theorem cast {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (i : Usize) (hi : i.val < (seat g).hand.length)
    (hl : ¬((seat g).hand.val[i.val]!.val = 0 ∨ (seat g).hand.val[i.val]!.val = 7 ∨ (seat g).hand.val[i.val]!.val = 19))
    (hm : Mana.Payable (seat g).board.val (seat g).hand.val[i.val]!) :
    Game.apply g g.actor (.Cast i) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (DeploymentInvariant.cast_valid h.toInv hp ho i hi hl hm)
  rintro ⟨result,r⟩ ⟨hok,hi,ids,_,he⟩
  exact ⟨hok,hi,frame_budget h.draws ho (deployment_frame he)⟩

theorem concede {decks g} (h : Inv decks g) (ho : g.outcome = none) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (TurnOutcomes.concede h.toInv ho)
  rintro ⟨result,r⟩ ⟨hok,rfl⟩
  exact ⟨hok,TurnOutcomes.concession_valid h.toInv ho,
    frame_budget h.draws ho ⟨rfl,fun _ => rfl⟩⟩

end TurnFrames
