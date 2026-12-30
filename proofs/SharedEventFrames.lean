import SharedCreditFrames
import EventCapacity
import CounterCreditInstruction

open Aeneas Aeneas.Std mtg_engine
namespace SharedEventFrames
noncomputable section

def events (p : TwoDeck.Permanent) : Nat :=
  EventCapacity.board ⟨0#u8,SharedCreditFrames.card p.card,p.token,false,false,0#u16,0#u16,spells.Temporary.NONE⟩

@[simp] theorem events_view (p : Permanent) : events (TwoDeck.permanent p) = EventCapacity.board p := by
  simp [events,TwoDeck.permanent,SharedCreditFrames.card_val,EventCapacity.board]

theorem damage_seat (s r : Seat) (id : U8) (amount : U16)
    (effect : InteractionCreatureTargets.SeatEffect s r id amount) :
    r.board.val.map EventCapacity.board = s.board.val.map EventCapacity.board := by
  have mapped := congrArg (List.map events) effect.2.2.2.2
  have same : (fun p => events (InteractionCreatureDamage.marked id amount p)) = EventCapacity.board := by
    funext p
    simp [InteractionCreatureDamage.marked,events,TwoDeck.permanent,SharedCreditFrames.card_val,EventCapacity.board]
  simpa only [List.map_map,Function.comp_def,events_view,same] using mapped

theorem modified_board (before after : alloc.vec.Vec Permanent) (change : spells.Modification) (id : U8)
    (effect : SpellModify.BoardResult before after change id) :
    after.val.map EventCapacity.board = before.val.map EventCapacity.board := by
  have mapped := congrArg (List.map events) effect
  have same : (fun p => events (if p.id = id then SpellModify.changed change p else TwoDeck.permanent p)) = EventCapacity.board := by
    funext p
    split <;> simp [SpellModify.changed,events,TwoDeck.permanent,SharedCreditFrames.card_val,EventCapacity.board]
  simpa only [List.map_map,Function.comp_def,events_view,same] using mapped

theorem damage (g after : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount after) : EventCapacity.remaining after = EventCapacity.remaining g := by
  cases target with
  | Player player =>
    obtain ⟨life,hl,rfl⟩ := effect
    cases player <;> simp [EventCapacity.remaining,EventCapacity.seat,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
  | Creature id =>
    simp only [SpellDamage.Effect] at effect
    split_ifs at effect with legal
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      have a := damage_seat _ _ id amount h0
      have b := damage_seat _ _ id amount h1
      simp [EventCapacity.remaining,EventCapacity.seat,Array.set_val_eq,h0.2.1,h0.2.2.1,h1.2.1,h1.2.2.1,a,b]
    · subst after; rfl

theorem modify (g after : Game) (id : U8) (change : spells.Modification)
    (effect : SpellModify.ModifiedGame g after change id) : EventCapacity.remaining after = EventCapacity.remaining g := by
  obtain ⟨b0,b1,h0,h1,rfl⟩ := effect
  have a := modified_board _ _ change id h0
  have b := modified_board _ _ change id h1
  simp [EventCapacity.remaining,EventCapacity.seat,SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,a,b]

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (effect : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed after) :
    EventCapacity.remaining after = EventCapacity.remaining g := by
  obtain ⟨s,hd,rfl⟩ := effect
  have cards := (hd.2.2.2.2.2.2.1.map EventCapacity.card).sum_eq
  cases controller : spell.controller <;>
    simp [SpellDraw.inventory,EventCapacity.remaining,EventCapacity.seat,
      OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
      controller,hd.2.2.2.2.2.1,List.map_append,List.sum_append] at cards ⊢ <;> omega

theorem counter_board (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8)
    (effect : CounterScan.BoardResult before after amount id) :
    (after.val.map EventCapacity.board).sum = (before.val.map EventCapacity.board).sum := by
  have mapped := congrArg (fun xs : List (Permanent × Nat) =>
    (xs.map (fun entry => EventCapacity.board entry.1)).sum) effect
  simp [List.map_map,Function.comp_def,CounterScan.view,CounterScan.changed,EventCapacity.board,apply_ite] at mapped
  exact mapped

theorem counters (g after : Game) (amount : U16) (id : U8)
    (effect : CounterInstruction.ModifiedGame g after amount id) :
    EventCapacity.remaining after = EventCapacity.remaining g := by
  obtain ⟨b0,b1,h0,h1,rfl⟩ := effect
  have zero := counter_board _ _ amount id h0
  have one := counter_board _ _ amount id h1
  simp [EventCapacity.remaining,EventCapacity.seat,CounterScan.withBoard,CounterEffect.seatAt,Array.set_val_eq,zero,one]

#print axioms damage
#print axioms modify
#print axioms draw
#print axioms counters
end
end SharedEventFrames
