import EventCapacity
import InteractionResolution

open Aeneas Aeneas.Std mtg_engine
namespace EventCreditCreature
noncomputable section

/-- A physical trigger card transfers its single capture credit to either a
latent death ability or a newly captured ETB entry. -/
theorem transfer (spell : StackSpell) (id : U8)
    (ordinary : spell.ability = none)
    (notSpell : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program) :
    EventCapacity.board
        ⟨id,spell.card,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩ +
      (TriggerEventEffect.emitted spell.card spell.controller id .EntersBattlefield).length = EventCapacity.stack spell := by
  cases ability : (Mana.facts spell.card).ability
  case Spell program => exact False.elim (notSpell program ability)
  case Triggered trigger =>
    cases event : trigger.event <;>
      simp [EventCapacity.board,EventCapacity.stack,EventCapacity.card,ordinary,
        TriggerEventEffect.emitted,ability,event,TriggerEventEffect.same,Nat.add_comm]
  all_goals simp [EventCapacity.board,EventCapacity.stack,EventCapacity.card,ordinary,
    TriggerEventEffect.emitted,ability]

/-- A popped creature reserves its credit before allocating. The actual Rust
resolution and event capture preserve the event budget. -/
@[step] theorem resolves (g : Game) (spell : StackSpell)
    (reserved : EventCapacity.remaining g + EventCapacity.stack spell ≤ 80)
    (ordinary : spell.ability = none) (hc : spell.card.val < 60)
    (notDamage : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second)
    (notSpell : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program)
    (boardRoom : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max)
    (idRoom : g.next_id.val < 255)
    (pendingRoom : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell g spell ⦃ r => EventCapacity.Budget r ⦄ := by
  have credit := transfer spell g.next_id ordinary notSpell
  apply WP.spec_mono (InteractionResolution.creature_resolves_expanded g spell ordinary hc
    notDamage notSpell boardRoom idRoom pendingRoom)
  rintro r ⟨board,next,batch,nextId,appended,pending,active,result⟩
  rw [result]
  cases controller : spell.controller <;>
    simp [EventCapacity.Budget,EventCapacity.remaining,EventCapacity.seat,
      OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
      controller,appended,pending,alloc.vec.Vec.length,List.map_append,List.sum_append,nextId] at reserved credit ⊢
  all_goals omega

#print axioms transfer
#print axioms resolves
end
end EventCreditCreature
