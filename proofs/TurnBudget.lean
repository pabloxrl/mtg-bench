import TurnPreserve

open Aeneas Aeneas.Std mtg_engine
namespace TurnBudget
open TurnCleanup

def libraries (g : Game) : Nat :=
  (TwoDeck.atPlayer g.seats .one).library.length + (TwoDeck.atPlayer g.seats .two).library.length

theorem effect_budget {g r} (ho : g.outcome = none) (he : Effect g r)
    (hb : TurnState.DrawBudget (TwoDeck.abstract g))
    (hid : DeploymentState.Budget (TwoDeck.abstract g)) :
    TurnState.DrawBudget (TwoDeck.abstract r) ∧ DeploymentState.Budget (TwoDeck.abstract r) := by
  by_cases hlarge : 7 < (seatAt g g.active).hand.length
  · simp only [Effect,hlarge,↓reduceIte] at he
    subst r; exact ⟨hb,hid⟩
  · simp only [Effect,hlarge,↓reduceIte] at he
    obtain ⟨s0,s1,ready,library,hand,turn,h0,h1,hr,hturn,hdraw⟩ := he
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
      rcases hdraw with ⟨hempty,hlib,hhand,rfl⟩ | ⟨c,hlib,hhand,rfl⟩
      all_goals
        have hlength := congrArg List.length hlib
        simp only [List.length_append,List.length_singleton,List.length_nil] at hlength
        simp only [TurnState.DrawBudget,DeploymentState.Budget,DeploymentState.used,
          TwoDeck.abstract,TwoDeck.seat,List.length_map,ho,Option.map_none,↓reduceIte] at hb hid ⊢
        simp [ha,Foundation.other,OpeningTransition.actorIndex,TwoDeck.atPlayer,
          Array.set_val_eq,hturn,hl0,hl1,hg0,hg1,hrl,hrg] at hb hid ⊢
        simp [TwoDeck.atPlayer,hrl,hl0,hl1] at hlength
        simp [TwoDeck.atPlayer] at hlen0 hlen1 hrb
        try simp only [hlib,List.length_nil]
        constructor <;> omega

end TurnBudget
