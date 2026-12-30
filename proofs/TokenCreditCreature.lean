import TokenCapacity
import InteractionResolution

open Aeneas Aeneas.Std mtg_engine
namespace TokenCreditCreature
noncomputable section

/-- One physical allocation consumes one credit. Remaining credits belong
exactly to the latent death trigger or the newly captured ETB trigger. -/
theorem transfer (spell : StackSpell) (id : U8)
    (ordinary : spell.ability = none)
    (notSpell : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program) :
    1 + TokenCapacity.board
        ⟨id,spell.card,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩ +
      ((TriggerEventEffect.emitted spell.card spell.controller id .EntersBattlefield).map
        (fun entry => TokenCapacity.program entry.program)).sum = TokenCapacity.stack spell := by
  cases ability : (Mana.facts spell.card).ability
  case Spell program => exact False.elim (notSpell program ability)
  case Triggered trigger =>
    cases event : trigger.event <;>
      simp [TokenCapacity.board,TokenCapacity.stack,TokenCapacity.card,ordinary,
        TriggerEventEffect.emitted,ability,event,TriggerEventEffect.same,Nat.add_comm]
  all_goals simp [TokenCapacity.board,TokenCapacity.stack,TokenCapacity.card,ordinary,
    TriggerEventEffect.emitted,ability]

/-- A popped creature reserves its credit before allocating. The actual Rust
resolution and event capture preserve the weighted lifetime budget. -/
@[step] theorem resolves (g : Game) (spell : StackSpell)
    (reserved : g.next_id.val + TokenCapacity.remaining g + TokenCapacity.stack spell ≤ 240)
    (ordinary : spell.ability = none) (hc : spell.card.val < 60)
    (notDamage : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second)
    (notSpell : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program)
    (boardRoom : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max)
    (pendingRoom : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell g spell ⦃ r => TokenCapacity.Budget r ⦄ := by
  have credit := transfer spell g.next_id ordinary notSpell
  have idRoom : g.next_id.val < 255 := by omega
  apply WP.spec_mono (InteractionResolution.creature_resolves_expanded g spell ordinary hc
    notDamage notSpell boardRoom idRoom pendingRoom)
  rintro r ⟨board,next,batch,nextId,appended,pending,active,result⟩
  rw [result]
  cases controller : spell.controller <;>
    simp [TokenCapacity.Budget,TokenCapacity.remaining,TokenCapacity.seat,
      OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
      controller,appended,pending,List.map_append,List.sum_append,nextId] at reserved credit ⊢
  all_goals omega

#print axioms transfer
#print axioms resolves
end
end TokenCreditCreature
