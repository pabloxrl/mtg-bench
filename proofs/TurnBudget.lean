import TurnPreserve

open Aeneas Aeneas.Std mtg_engine
namespace TurnBudget
open TurnCleanup

def libraries (g : Game) : Nat :=
  (TwoDeck.atPlayer g.seats .one).library.length + (TwoDeck.atPlayer g.seats .two).library.length

theorem effect_budget {g r} (ho : g.outcome = none) (point : g.priority_point = none) (he : Effect g r)
    (hb : TurnState.DrawBudget (TwoDeck.abstract g))
    (hid : DeploymentState.Budget (TwoDeck.abstract g)) :
    TurnState.DrawBudget (TwoDeck.abstract r) ∧ DeploymentState.Budget (TwoDeck.abstract r) := by
  by_cases hlarge : 7 < (seatAt g g.active).hand.length
  · simp only [Effect,InteractionCleanup.Effect,hlarge,↓reduceIte] at he
    subst r; exact ⟨hb,hid⟩
  · simp only [Effect,InteractionCleanup.Effect,hlarge,↓reduceIte] at he
    obtain ⟨s0,s1,ready,turn,h0,h1,hr,hturn,frame⟩ := he
    have hl0 := h0.library
    have hl1 := h1.library
    have hg0 := h0.graveyard
    have hg1 := h1.graveyard
    have hlen0 := congrArg List.length h0.board
    have hlen1 := congrArg List.length h1.board
    simp only [List.length_map] at hlen0 hlen1
    cases ha : g.active
    all_goals
      simp [ha] at hr
      have hrl := hr.library
      have hrg := hr.graveyard
      have hrb := congrArg List.length hr.board
      simp only [List.length_map] at hrb
      subst r
      simp only [TurnState.DrawBudget,DeploymentState.Budget,DeploymentState.used,
        TwoDeck.abstract,TwoDeck.seat,List.length_map,ho,Option.map_none,↓reduceIte] at hb hid ⊢
      simp [ha,Foundation.other,OpeningTransition.actorIndex,TwoDeck.atPlayer,
        Array.set_val_eq,hturn,hl0,hl1,hg0,hg1,hrl,hrg,point,TwoDeck.priorityPoint] at hb hid ⊢
      simp [TwoDeck.atPlayer] at hlen0 hlen1 hrb
      constructor <;> omega

end TurnBudget
