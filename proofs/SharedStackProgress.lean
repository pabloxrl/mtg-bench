import SharedResolverSpec
import SharedProgressRank

open Aeneas Aeneas.Std mtg_engine
namespace SharedStackProgress
open SharedProgressRank
noncomputable section

theorem popped (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) :
    priority (InteractionStack.popped g rest) + 30 * TokenCapacity.stack spell +
      20 * (if spell.ability.isNone then EventCapacity.card spell.card else 0) + 10 = priority g := by
  cases payload : spell.ability <;>
    simp [priority,TokenCapacity.remaining,futureEvents,futureStack,InteractionStack.popped,
      top,alloc.vec.Vec.length,payload] <;> omega

theorem creature (g r : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (ordinary : spell.ability = none)
    (notSpell : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p)
    (h : SharedResolverSpec.Creature (InteractionStack.popped g rest) spell r) :
    priority r + 28 ≤ priority g := by
  have tokens := TokenCreditCreature.transfer spell g.next_id ordinary notSpell
  have events := EventCreditCreature.transfer spell g.next_id ordinary notSpell
  have pop := popped g rest spell top
  obtain ⟨board,next,batch,nextId,appended,pending,active,state⟩ := h
  rw [state]
  cases controller : spell.controller <;>
    simp [priority,TokenCapacity.remaining,TokenCapacity.seat,futureEvents,EventCapacity.seat,
      SharedPotential.unspent,InteractionStack.popped,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller,appended,pending,
      ActivatedPotential.credit,alloc.vec.Vec.length,ordinary,EventCapacity.stack] at pop tokens events ⊢
  all_goals omega

#print axioms popped
#print axioms creature
end
end SharedStackProgress
