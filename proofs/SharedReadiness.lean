import SharedCore
import SharedZoneBounds
import SharedEventBounds

open Aeneas Aeneas.Std mtg_engine
namespace SharedReadiness

theorem targets (decks : Player → cards.Deck) (g : Game) (core : SharedCore.Core decks g) :
    SharedTargets.Ready g := by
  refine ⟨SharedObjectBounds.boards g core.resources.1 core.resources.2.1,core.board,?_⟩
  intro i
  fin_cases i
  · exact InteractionIdentity.board_unique g core.resources.1 .One
  · exact InteractionIdentity.board_unique g core.resources.1 .Two

theorem draw (decks : Player → cards.Deck) (g : Game) (core : SharedCore.Core decks g)
    (spell : StackSpell) (amount : U16) : SharedInstruction.Ready g spell (.Draw .Controller (.Fixed amount)) :=
  SharedZoneBounds.draw decks g core.inventory spell amount

theorem destroy (decks : Player → cards.Deck) (g : Game) (core : SharedCore.Core decks g)
    (spell : StackSpell) (slot : spells.TargetSlot) : SharedInstruction.Ready g spell (.Destroy slot) := by
  refine ⟨SharedObjectBounds.boards g core.resources.1 core.resources.2.1,?_,core.board,
    SharedEventBounds.capture_room g core.events core.resources.1 core.resources.2.1⟩
  intro i
  have zones := SharedZoneBounds.physical decks g core.inventory i
  omega

theorem counters (g : Game) (spell : StackSpell) (slot : spells.TargetSlot) (amount : U16)
    (reserved : CounterCapacity.used g + CounterCapacity.remaining g + amount.val ≤ 320) :
    SharedInstruction.Ready g spell (.AddCounters slot (.Fixed amount)) :=
  SharedObjectBounds.counter_safe g amount reserved

theorem tokens (decks : Player → cards.Deck) (g : Game) (core : SharedCore.Core decks g)
    (spell : StackSpell) (definition : tokens.Definition) (amount : U16)
    (reserved : g.next_id.val + TokenCapacity.remaining g + amount.val ≤ 240) :
    SharedInstruction.Ready g spell (.CreateTokens .Controller definition (.Fixed amount)) := by
  have boards := SharedObjectBounds.boards g core.resources.1 core.resources.2.1
  have board : (TokenAllocation.seatAt g spell.controller).board.length ≤ 240 := by
    cases controller : spell.controller
    · exact boards 0
    · exact boards 1
  have big : 480 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
  constructor <;> omega

#print axioms targets
#print axioms destroy
#print axioms counters
#print axioms tokens
end SharedReadiness
