import SharedCreditFrames

open Aeneas Aeneas.Std mtg_engine
namespace SharedCreditsUnchanged
noncomputable section

structure Same (g after : Game) : Prop where
  allocation : TokenCapacity.remaining after = TokenCapacity.remaining g
  counters : CounterCapacity.remaining after = CounterCapacity.remaining g
  used : CounterCapacity.used after = CounterCapacity.used g
  identity : after.next_id = g.next_id

theorem damage (g after : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount after) : Same g after := by
  cases target with
  | Player player =>
    obtain ⟨life,hl,rfl⟩ := effect
    cases player <;> constructor <;>
      simp [TokenCapacity.remaining,TokenCapacity.seat,CounterCapacity.remaining,CounterCapacity.seat,
        CounterCapacity.used,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
  | Creature id =>
    simp only [SpellDamage.Effect] at effect
    split_ifs at effect with legal
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      have a := SharedCreditFrames.damage_seat _ _ id amount h0
      have b := SharedCreditFrames.damage_seat _ _ id amount h1
      constructor <;>
        simp [TokenCapacity.remaining,TokenCapacity.seat,CounterCapacity.remaining,CounterCapacity.seat,
          CounterCapacity.used,Array.set_val_eq,h0.2.1,h0.2.2.1,h1.2.1,h1.2.2.1,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
    · subst after; constructor <;> rfl

theorem modify (g after : Game) (id : U8) (change : spells.Modification)
    (effect : SpellModify.ModifiedGame g after change id) : Same g after := by
  obtain ⟨b0,b1,h0,h1,rfl⟩ := effect
  have a := SharedCreditFrames.modified_board _ _ change id h0
  have b := SharedCreditFrames.modified_board _ _ change id h1
  constructor <;>
    simp [TokenCapacity.remaining,TokenCapacity.seat,CounterCapacity.remaining,CounterCapacity.seat,
      CounterCapacity.used,SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,
      a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (effect : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed after) :
    Same g after := by
  obtain ⟨s,hd,rfl⟩ := effect
  have alloc := (hd.2.2.2.2.2.2.1.map TokenCapacity.card).sum_eq
  have count := (hd.2.2.2.2.2.2.1.map CounterCapacity.card).sum_eq
  cases controller : spell.controller <;> constructor <;>
    simp [SpellDraw.inventory,TokenCapacity.remaining,TokenCapacity.seat,CounterCapacity.remaining,CounterCapacity.seat,
      CounterCapacity.used,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
      controller,hd.2.2.2.2.2.1,List.map_append,List.sum_append] at alloc count ⊢ <;> omega

#print axioms damage
#print axioms modify
#print axioms draw
end
end SharedCreditsUnchanged
