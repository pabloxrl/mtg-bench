import SharedMainMenu
import SharedCore
import SharedObjectBounds
import SpellDomain

open Aeneas Aeneas.Std mtg_engine
namespace SharedLegalMenu
open InteractionActivation

noncomputable def menu (g : Game) : List Action :=
  if g.priority_point.isSome then SharedGameMenu.priority g else SharedMainMenu.menu g

/-- Exact, ordered legal spell menus for both main phases and every explicit
    priority window, including data-defined target filtering. -/
@[step] theorem legal (g : Game) (live : g.outcome = none)
    (empty : g.triggers.pending.val = [])
    (priority : InteractionInvariant.HasPriority g)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (seat g).board.length ≤ 240) (hac : ∀ p ∈ (seat g).board.val, p.card.val < 60)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 60) :
    Game.legal_actions g ⦃ r => r.length ≤ 1075983642 ∧ r.val = menu g ⦄ := by
  cases point : g.priority_point with
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    simpa only [menu,point,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using
      SharedMainMenu.legal_order g live empty phase point hb hc unique
        (by simpa only [InteractionInventory.actor_seat] using ha)
        (by simpa only [InteractionInventory.actor_seat] using hac) hh hhand
  | some window =>
    simp only [Game.legal_actions,live,point,core.option.Option.is_some,
      Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte,
      TriggerPlacement.empty_actor_eq _ empty, bind_ok]
    apply WP.spec_mono (SharedGameMenu.priority_order g hb hc unique ha hac hh hhand)
    intro r hr
    exact ⟨by omega,by simpa [menu,point] using hr.2⟩

/-- Physical-card conservation bounds the hand, while lifetime allocation
and global identity bound the token-bearing battlefield independently. -/
@[step] theorem from_core (decks : Player → cards.Deck) (g : Game)
    (core : SharedCore.Core decks g) (empty : g.triggers.pending.val = [])
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g) :
    Game.legal_actions g ⦃ r => r.length ≤ 1075983642 ∧ r.val = menu g ⦄ := by
  have boards := SharedObjectBounds.boards g core.resources.1 core.resources.2.1
  have hand : (seat g).hand.length ≤ 40 := by
    have count := SharedInventory.total decks g core.inventory g.actor
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,
      InteractionInventory.actor_seat] at count
    change (seat g).hand.val.length ≤ 40
    omega
  have cards : ∀ c ∈ (seat g).hand.val, c.val < 60 := by
    intro c member
    apply SharedInventory.supported decks g core.inventory g.actor c
    simp [SharedInventory.inventory,SpellDestroy.seatInventory,InteractionInventory.actor_seat,member]
  apply legal g live empty priority boards core.board (SpellDomain.unique g core.resources.1)
    ?_ ?_ hand cards
  · cases actor : g.actor
    · simpa [seat,OpeningTransition.actorIndex,actor] using boards 0
    · simpa [seat,OpeningTransition.actorIndex,actor] using boards 1
  · intro p member
    cases actor : g.actor
    · exact core.board 0 p (by simpa [seat,OpeningTransition.actorIndex,actor] using member)
    · exact core.board 1 p (by simpa [seat,OpeningTransition.actorIndex,actor] using member)

#print axioms legal
#print axioms from_core
end SharedLegalMenu
