import SharedInstruction
import TokenCapacity
import CounterCapacity

open Aeneas Aeneas.Std mtg_engine
namespace SharedCreditFrames
noncomputable section

/-- Decode only the scalar card handle in the already-established observation
relation. This is bookkeeping for resource weights, not another rules engine. -/
def card (n : Nat) : cards.Card :=
  if h : n < 2^UScalarTy.Usize.numBits then UScalar.ofNatCore n h else 0#usize

theorem card_val (c : cards.Card) : card c.val = c := by
  have bound : c.val < 2^UScalarTy.Usize.numBits := c.bv.isLt
  simp only [card,bound,↓reduceDIte]
  apply UScalar.eq_of_val_eq
  exact UScalar.ofNatCore_val_eq bound

def allocation (p : TwoDeck.Permanent) : Nat :=
  TokenCapacity.board ⟨0#u8,card p.card,p.token,false,false,0#u16,0#u16,spells.Temporary.NONE⟩

def counters (p : TwoDeck.Permanent) : Nat :=
  CounterCapacity.board ⟨0#u8,card p.card,p.token,false,false,0#u16,0#u16,spells.Temporary.NONE⟩

@[simp] theorem allocation_view (p : Permanent) : allocation (TwoDeck.permanent p) = TokenCapacity.board p := by
  simp [allocation,TwoDeck.permanent,card_val,TokenCapacity.board]

@[simp] theorem counters_view (p : Permanent) : counters (TwoDeck.permanent p) = CounterCapacity.board p := by
  simp [counters,TwoDeck.permanent,card_val,CounterCapacity.board]

/-- Damage changes neither latent programs nor counters already on objects. -/
theorem damage_seat (s r : Seat) (id : U8) (amount : U16)
    (effect : InteractionCreatureTargets.SeatEffect s r id amount) :
    r.board.val.map TokenCapacity.board = s.board.val.map TokenCapacity.board ∧
    r.board.val.map CounterCapacity.board = s.board.val.map CounterCapacity.board ∧
    r.board.val.map (fun p => p.plus_one_counters.val) = s.board.val.map (fun p => p.plus_one_counters.val) := by
  have alloc := congrArg (List.map allocation) effect.2.2.2.2
  have count := congrArg (List.map counters) effect.2.2.2.2
  have used := congrArg (List.map TwoDeck.Permanent.plusOneCounters) effect.2.2.2.2
  have a : (fun p => allocation (InteractionCreatureDamage.marked id amount p)) = TokenCapacity.board := by
    funext p
    simp [InteractionCreatureDamage.marked,allocation,TwoDeck.permanent,card_val,TokenCapacity.board]
  have c : (fun p => counters (InteractionCreatureDamage.marked id amount p)) = CounterCapacity.board := by
    funext p
    simp [InteractionCreatureDamage.marked,counters,TwoDeck.permanent,card_val,CounterCapacity.board]
  refine ⟨?_,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def,allocation_view,a] using alloc
  · simpa only [List.map_map,Function.comp_def,counters_view,c] using count
  · simpa [List.map_map,Function.comp_def,InteractionCreatureDamage.marked,TwoDeck.permanent] using used

/-- Temporary power/toughness and keyword changes preserve both credit kinds. -/
theorem modified_board (before after : alloc.vec.Vec Permanent) (change : spells.Modification) (id : U8)
    (effect : SpellModify.BoardResult before after change id) :
    after.val.map TokenCapacity.board = before.val.map TokenCapacity.board ∧
    after.val.map CounterCapacity.board = before.val.map CounterCapacity.board ∧
    after.val.map (fun p => p.plus_one_counters.val) = before.val.map (fun p => p.plus_one_counters.val) := by
  have alloc := congrArg (List.map allocation) effect
  have count := congrArg (List.map counters) effect
  have used := congrArg (List.map TwoDeck.Permanent.plusOneCounters) effect
  have a : (fun p => allocation (if p.id = id then SpellModify.changed change p else TwoDeck.permanent p)) = TokenCapacity.board := by
    funext p
    split <;> simp [SpellModify.changed,allocation,TwoDeck.permanent,card_val,TokenCapacity.board]
  have c : (fun p => counters (if p.id = id then SpellModify.changed change p else TwoDeck.permanent p)) = CounterCapacity.board := by
    funext p
    split <;> simp [SpellModify.changed,counters,TwoDeck.permanent,card_val,CounterCapacity.board]
  refine ⟨?_,?_,?_⟩
  · simpa only [SpellModify.BoardResult,List.map_map,Function.comp_def,allocation_view,a] using alloc
  · simpa only [SpellModify.BoardResult,List.map_map,Function.comp_def,counters_view,c] using count
  · simpa [SpellModify.BoardResult,List.map_map,Function.comp_def,SpellModify.changed,TwoDeck.permanent,apply_ite] using used

#print axioms damage_seat
#print axioms modified_board
end
end SharedCreditFrames
