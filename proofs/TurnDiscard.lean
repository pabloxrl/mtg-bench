import TurnPass
import TurnDiscardState

open Aeneas Aeneas.Std mtg_engine
namespace TurnDiscard
open TurnPreserve TurnCleanup DeploymentAPI OpeningTransition

def normalized (g : Game) (hand graveyard : alloc.vec.Vec cards.Card) :=
  {TurnAPI.discarded g hand graveyard with phase := Phase.Main2}

theorem abstract_discard (g : Game) (i : Usize) (hand graveyard : alloc.vec.Vec cards.Card)
    (hh : hand.val = (seat g).hand.val.eraseIdx i.val)
    (hg : graveyard.val = (seat g).graveyard.val ++ [(seat g).hand.val[i.val]!]) :
    TwoDeck.abstract (normalized g hand graveyard) = TurnDiscardState.discard (TwoDeck.abstract g) i.val := by
  cases ha : g.actor
  all_goals
    simp only [TwoDeck.abstract,TurnDiscardState.discard,normalized,TurnAPI.discarded]
    congr 1
    funext p
    cases p <;>
    simp [TwoDeck.atPlayer,TwoDeck.player,TwoDeck.seat,TurnDiscardState.discardSeat,
      seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq,hh,hg,
      List.eraseIdx_map,DeploymentInvariant.card_at,DeploymentInvariant.card_default]

theorem prepared {decks g} (h : Inv decks g) (hp : g.phase = .Cleanup) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none)
    (i : Usize) (hi : i.val < (seat g).hand.length)
    (hand graveyard : alloc.vec.Vec cards.Card)
    (hh : hand.val = (seat g).hand.val.eraseIdx i.val)
    (hg : graveyard.val = (seat g).graveyard.val ++ [(seat g).hand.val[i.val]!]) :
    Inv decks (normalized g hand graveyard) := by
  have hab := abstract_discard g i hand graveyard hh hg
  refine ⟨⟨?_,?_,?_,?_,h.triggers_empty,?_,h.legacy⟩,?_,?_⟩
  · rw [hab]
    apply TurnDiscardState.valid h.valid (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
      (by simp [TwoDeck.abstract,point]) (by simp [TwoDeck.abstract,holder])
      (by simp [TwoDeck.abstract,ho]) i.val
    cases ha : g.actor <;>
      simpa [TwoDeck.abstract,TwoDeck.atPlayer,TwoDeck.player,TwoDeck.seat,seat,
        OpeningRound.get,actorFin,actorIndex,ha] using hi
  · have hb := h.budget
    rw [hab]
    cases ha : g.actor <;>
      simp [DeploymentState.Budget,DeploymentState.used,TurnDiscardState.discard,
        TurnDiscardState.discardSeat,TwoDeck.abstract,TwoDeck.player,ha] at hb ⊢ <;> omega
  · have hc := h.clock
    rw [hab]
    cases ha : g.actor <;> simpa [TwoDeck.LifeClock,TwoDeck.lifeCeiling,TwoDeck.combatAllowance,
      TurnDiscardState.discard,TurnDiscardState.discardSeat,
      TwoDeck.abstract,TwoDeck.phase,TwoDeck.player,ha,hp,point] using hc
  · apply SpellTurnResources.boards g _ h.resources
    · intro j
      fin_cases j <;> cases ha : g.actor <;>
        simp [normalized,TurnAPI.discarded,seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq]
    · cases ha : g.actor <;>
        simp [SpellResource.graveCredit,SpellResource.credits,normalized,TurnAPI.discarded,
          seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq,hg]
  · apply DeploymentPlain.boards_eq h.plain
    intro j
    fin_cases j <;> cases ha : g.actor <;>
      simp [normalized,TurnAPI.discarded,seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq]
  · have hb := h.draws
    rw [hab]
    cases ha : g.actor <;>
      simpa [TurnState.DrawBudget,TurnDiscardState.discard,TurnDiscardState.discardSeat,
        TwoDeck.abstract,TwoDeck.player,ha] using hb
  · apply SpellBoardTypes.cards g _ h.permanents
    intro j
    fin_cases j <;> cases ha : g.actor <;>
      simp [normalized,TurnAPI.discarded,seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq]

theorem discard {decks g} (h : Inv decks g) (hp : g.phase = .Cleanup) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none)
    (i : Usize) (hi : i.val < (seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have ht := TurnState.live_turn_bound h.draws (by simp [TwoDeck.abstract,ho])
  have hb : ∀ p, (seatAt g p).board.length ≤ 40 := by
    intro p
    simpa [TwoDeck.abstract,TwoDeck.seat,seatAt,InteractionCleanup.seatAt] using (h.valid.1 (TwoDeck.player p)).2.2.2.2.2.1
  have hh : ∀ p, (seatAt g p).hand.length ≤ 40 := by
    intro p
    simpa [TwoDeck.abstract,TwoDeck.seat,seatAt,InteractionCleanup.seatAt] using (h.valid.1 (TwoDeck.player p)).2.2.1
  have hl : ∀ p, (seatAt g p).library.length ≤ 40 := by
    intro p
    simpa [TwoDeck.abstract,TwoDeck.seat,seatAt,InteractionCleanup.seatAt] using (h.valid.1 (TwoDeck.player p)).2.2.2.1
  have hg : (seat g).graveyard.length ≤ 40 := by
    have hs := (h.valid.1 (TwoDeck.player g.actor)).2.2.2.2.1
    cases ha : g.actor <;>
      simpa [TwoDeck.abstract,TwoDeck.atPlayer,TwoDeck.player,TwoDeck.seat,seat,
        OpeningRound.get,actorFin,actorIndex,ha] using hs
  apply WP.spec_mono (TurnAPI.discard g hp point ho hb hh hl hg ht h.triggers_empty i hi)
  rintro ⟨result,r⟩ ⟨hok,hand,graveyard,hhand,hgrave,he⟩
  refine ⟨hok,?_⟩
  have hn := prepared h hp point holder ho i hi hand graveyard hhand hgrave
  have stack_empty : g.stack.val = [] := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩
    have he := empty ⟨by simp [TwoDeck.abstract,TwoDeck.phase,hp],
      by simp [TwoDeck.abstract,TwoDeck.phase,hp],by simp [TwoDeck.abstract,point]⟩
    exact List.map_eq_nil_iff.mp he
  apply TurnPass.preserves hn rfl point holder stack_empty ho
  simpa [normalized,TurnAPI.discarded,hp] using he

end TurnDiscard
