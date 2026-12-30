import SharedExactAllocation
import TokenCreditCreature
import CounterCreditCreature

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactCreature
noncomputable section

/-- A popped creature reserves its credit before allocating. The actual Rust
resolution and event capture preserve the weighted lifetime budget. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game) (spell : StackSpell)
    (reserved : g.next_id.val + TokenCapacity.remaining g + TokenCapacity.stack spell ≤ SharedExactAllocation.limit decks)
    (counterReserved : CounterCapacity.used g + CounterCapacity.remaining g + CounterCapacity.stack spell ≤ 16)
    (ordinary : spell.ability = none) (hc : spell.card.val < 60)
    (notDamage : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second)
    (notSpell : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program)
    (boardRoom : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max)
    (pendingRoom : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell g spell ⦃ r => SharedExactAllocation.Budget decks r ⦄ := by
  have credit := TokenCreditCreature.transfer spell g.next_id ordinary notSpell
  have counterCredit := CounterCreditCreature.transfer spell g.next_id ordinary notSpell
  have idRoom : g.next_id.val < 255 := by
    have bound := SharedExactAllocation.limit_bound decks
    omega
  apply WP.spec_mono (InteractionResolution.creature_resolves_expanded g spell ordinary hc
    notDamage notSpell boardRoom idRoom pendingRoom)
  rintro r ⟨board,next,batch,nextId,appended,pending,active,result⟩
  rw [result]
  cases controller : spell.controller <;>
    simp [SharedExactAllocation.Budget,TokenCapacity.remaining,TokenCapacity.seat,
      CounterCapacity.used,CounterCapacity.remaining,CounterCapacity.seat,
      OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
      controller,appended,pending,List.map_append,List.sum_append,nextId] at reserved counterReserved credit counterCredit ⊢
  all_goals constructor <;> omega

#print axioms resolves
end
end SharedExactCreature
