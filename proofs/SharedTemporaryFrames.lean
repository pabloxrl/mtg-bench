import SharedInstruction
import SpellResourcePost

open Aeneas Aeneas.Std mtg_engine
namespace SharedTemporaryFrames
open SpellResource SpellResourcePost

def stats (p : Permanent) : Int × Int := (p.temporary.power.val,p.temporary.toughness.val)

theorem zeros (g after : Game) (count : Nat) (positive : Nonnegative g)
    (same : ((objects after).map stats).Perm ((objects g).map stats ++ List.replicate count (0,0)))
    (grave : graveCredit g ≤ graveCredit after) : Growth g after 0 := by
  have pow := (same.map Prod.fst).sum_eq
  have tough := (same.map Prod.snd).sum_eq
  simp [List.map_map,Function.comp_def,stats] at pow tough
  refine ⟨?_,?_,?_,grave⟩
  · intro p hp
    have member := same.mem_iff.mp (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rcases List.mem_append.mp member with old | zero
    · obtain ⟨q,hq,equal⟩ := List.mem_map.mp old
      have a := congrArg Prod.fst equal
      have b := congrArg Prod.snd equal
      have prior := positive q hq
      simp only [stats] at a b
      omega
    · have equal := (List.mem_replicate.mp zero).2
      have a := congrArg Prod.fst equal
      have b := congrArg Prod.snd equal
      simp only [stats] at a b
      omega
  · simpa only [power,Nat.cast_zero,Int.add_zero] using pow.le
  · simpa only [toughness,Nat.cast_zero,Int.add_zero] using tough.le

theorem counter_board (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8)
    (effect : CounterScan.BoardResult before after amount id) :
    after.val.map stats = before.val.map stats := by
  have mapped := congrArg (List.map (fun entry : Permanent × Nat => stats entry.1)) effect
  unfold stats
  simpa [List.map_map,Function.comp_def,CounterScan.view,CounterScan.changed,stats,apply_ite] using mapped

theorem counters (g after : Game) (amount : U16) (id : U8)
    (effect : CounterInstruction.ModifiedGame g after amount id) (positive : Nonnegative g) :
    Growth g after 0 := by
  obtain ⟨b0,b1,h0,h1,rfl⟩ := effect
  have zero := counter_board _ _ amount id h0
  have one := counter_board _ _ amount id h1
  apply zeros g _ 0 positive
  · simp [objects,CounterScan.withBoard,CounterEffect.seatAt,Array.set_val_eq,
      List.map_append,zero,one]
  · simp [graveCredit,CounterScan.withBoard,CounterEffect.seatAt,Array.set_val_eq]

theorem token_board (before after : alloc.vec.Vec Permanent) (start : Nat)
    (origin : cards.Card) (definition : tokens.Definition) (amount : Nat)
    (effect : after.val.map TokenObjects.view = before.val.map TokenObjects.view ++
      TokenObjects.created start origin definition amount) :
    after.val.map stats = before.val.map stats ++ List.replicate amount (0,0) := by
  have mapped := congrArg (List.map (fun entry : Nat × Permanent => stats entry.2)) effect
  unfold stats
  simpa [List.map_map,List.map_append,Function.comp_def,TokenObjects.view,
    TokenObjects.created,TokenAllocation.newborn,stats,spells.Temporary.NONE] using mapped

theorem tokens (g after : Game) (spell : StackSpell) (definition : tokens.Definition)
    (amount : U16) (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell (.CreateTokens .Controller definition (.Fixed amount))
      first second failed after) (positive : Nonnegative g) : Growth g after 0 := by
  obtain ⟨_,board,next,result,advanced,created⟩ := effect
  have mapped := token_board _ board g.next_id.val spell.card definition amount.val created
  rw [result]
  apply zeros g _ amount.val positive
  · cases controller : spell.controller
    · simp [TokenAllocation.seatAt,TokenAllocation.seatIndex,controller] at mapped
      simp only [objects,TokenObjects.updated,controller,TokenAllocation.seatIndex]
      simp [Array.set_val_eq,List.map_append,mapped]
      have swap : (List.replicate amount.val ((0,0) : Int × Int) ++ g.seats.val[1].board.val.map stats).Perm
          (g.seats.val[1].board.val.map stats ++ List.replicate amount.val ((0,0) : Int × Int)) := List.perm_append_comm
      simpa only [List.append_assoc] using swap.append_left (g.seats.val[0].board.val.map stats)
    · simp [objects,TokenObjects.updated,TokenAllocation.seatIndex,TokenAllocation.seatAt,
        controller,Array.set_val_eq,List.map_append,List.append_assoc] at mapped ⊢
      rw [mapped]
  · cases controller : spell.controller <;>
      simp [graveCredit,TokenObjects.updated,TokenAllocation.seatIndex,TokenAllocation.seatAt,
        controller,Array.set_val_eq]

#print axioms counters
#print axioms tokens
end SharedTemporaryFrames
