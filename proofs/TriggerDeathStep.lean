import TriggerEventEffect
import AdvancedDeaths

open Aeneas Aeneas.Std mtg_engine
namespace TriggerDeathStep
open Mana
noncomputable section

def entries (dt : Array Bool 240#usize) (controller : Player) (p : Permanent) : List triggers.Captured :=
  if AdvancedDeaths.dead dt p && p.token.isNone then
    TriggerEventEffect.emitted p.card controller p.id .Dies else []

/-- The actual death-event scan captures only physical dying objects, before
removal. The captured snapshot uses the pre-removal controller and identity. -/
@[step] theorem scan_one (g : Game) (dt : Array Bool 240#usize) (seat : Usize)
    (controller : Player) (index : Usize) (hs : seat.val < 2)
    (s : Seat) (atSeat : g.seats.val[seat.val]'(by simpa using hs) = s)
    (inside : index.val < s.board.length) (boardRoom : s.board.length < Usize.max)
    (p : Permanent) (atIndex : s.board.val[index.val] = p)
    (card : p.card.val < 60) (identity : p.id.val < 240)
    (toughness : PermanentToughness.Bounds p)
    (pendingRoom : g.triggers.pending.length < Usize.max) :
    triggers.Game.remove_lethal_with_triggers_loop0_loop0.body dt seat controller g index
      ⦃ r => ∃ (batch : triggers.Batch) (next : Usize),
        next.val = index.val + 1 ∧
        batch.pending.val = g.triggers.pending.val ++ entries dt controller p ∧
        r = .cont ({g with triggers := batch},next) ⦄ := by
  have indexRoom : index.val + 1 ≤ Usize.max := by omega
  unfold triggers.Game.remove_lethal_with_triggers_loop0_loop0.body
  step as ⟨actual,actualEq⟩
  have he : actual = s := actualEq.trans atSeat
  rw [he]
  have less : index < alloc.vec.Vec.len s.board := by scalar_tac
  simp only [less,↓reduceIte]
  step as ⟨current,currentEq⟩
  have same : current = p := currentEq.trans atIndex
  rw [same,clone_permanent]
  simp only [bind_ok]
  rw [expanded_permanent_land_refines p card]
  simp only [bind_ok]
  split
  all_goals try
    step with PermanentToughness.lethal p card toughness as ⟨threshold,thresholdEq⟩
    rw [Foundation.engine_lethal_refines]
    simp only [bind_ok,MtgSpec.lethal]
    split
  all_goals try (
    step with UScalar.cast_inBounds_spec as ⟨id,idEq⟩
    step as ⟨hit,hitEq⟩
    have hitValue : hit = dt.val[p.id.val]! := by
      rw [hitEq]
      simp [idEq,getElem!_pos,identity]
    rw [hitValue]
    split)
  all_goals cases token : p.token <;> simp only [token,core.option.Option.is_none,
    Option.isNone_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,bind_ok]
  all_goals try step with TriggerEventEffect.capture g controller p.id p.card .Dies card pendingRoom
    as ⟨after,batch,result,pending,active⟩
  all_goals try rw [result]
  all_goals step as ⟨next,nextEq⟩
  all_goals first
    | refine ⟨batch,next,nextEq,?_,rfl⟩
    | refine ⟨g.triggers,next,nextEq,?_,rfl⟩
  all_goals simp_all [entries,AdvancedDeaths.dead]
  all_goals omega

#print axioms scan_one
end
end TriggerDeathStep
