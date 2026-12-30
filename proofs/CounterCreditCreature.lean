import CounterCapacity
import InteractionResolution

open Aeneas Aeneas.Std mtg_engine
namespace CounterCreditCreature
noncomputable section

/-- Physical creatures start with zero counters and transfer every reserved
addition to their latent death ability or captured ETB program. -/
theorem transfer (spell : StackSpell) (id : U8)
    (ordinary : spell.ability = none)
    (notSpell : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program) :
    CounterCapacity.board
        ⟨id,spell.card,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩ +
      ((TriggerEventEffect.emitted spell.card spell.controller id .EntersBattlefield).map
        (fun entry => CounterCapacity.program entry.program)).sum = CounterCapacity.stack spell := by
  cases ability : (Mana.facts spell.card).ability
  case Spell program => exact False.elim (notSpell program ability)
  case Triggered trigger =>
    cases event : trigger.event <;>
      simp [CounterCapacity.board,CounterCapacity.stack,CounterCapacity.card,ordinary,
        TriggerEventEffect.emitted,ability,event,TriggerEventEffect.same,Nat.add_comm]
  all_goals simp [CounterCapacity.board,CounterCapacity.stack,CounterCapacity.card,ordinary,
    TriggerEventEffect.emitted,ability]

/-- Actual creature resolution preserves the counter-growth budget. Identity
allocation has its own independent precondition. -/
@[step] theorem resolves (g : Game) (spell : StackSpell)
    (reserved : CounterCapacity.used g + CounterCapacity.remaining g + CounterCapacity.stack spell ≤ 320)
    (idRoom : g.next_id.val < 255)
    (ordinary : spell.ability = none) (hc : spell.card.val < 60)
    (notDamage : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second)
    (notSpell : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program)
    (boardRoom : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max)
    (pendingRoom : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell g spell ⦃ r => CounterCapacity.Budget r ⦄ := by
  have credit := transfer spell g.next_id ordinary notSpell
  apply WP.spec_mono (InteractionResolution.creature_resolves_expanded g spell ordinary hc
    notDamage notSpell boardRoom idRoom pendingRoom)
  rintro r ⟨board,next,batch,nextId,appended,pending,active,result⟩
  rw [result]
  cases controller : spell.controller <;>
    simp [CounterCapacity.Budget,CounterCapacity.used,CounterCapacity.remaining,CounterCapacity.seat,
      OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
      controller,appended,pending,List.map_append,List.sum_append,nextId] at reserved credit ⊢
  all_goals omega

#print axioms transfer
#print axioms resolves
end
end CounterCreditCreature
