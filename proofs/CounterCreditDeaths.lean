import CounterCapacity
import TriggerDeathStep

open Aeneas Aeneas.Std mtg_engine
namespace CounterCreditDeaths
noncomputable section

/-- A death event transfers the latent counter credit of a physical object.
Tokens carry neither this latent credit nor an inherited death ability. -/
theorem entry_credit (dt : Array Bool 240#usize) (controller : Player) (p : Permanent) :
    ((TriggerDeathStep.entries dt controller p).map (fun entry => CounterCapacity.program entry.program)).sum =
      if AdvancedDeaths.dead dt p then CounterCapacity.board p else 0 := by
  cases dead : AdvancedDeaths.dead dt p <;> cases token : p.token
  all_goals simp only [TriggerDeathStep.entries,dead,token,Option.isNone_none,Option.isNone_some,
    Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,List.map_nil,List.sum_nil,
    CounterCapacity.board,Option.isSome_none,Option.isSome_some]
  all_goals try rfl
  cases ability : (Mana.facts p.card).ability
  all_goals try simp [TriggerEventEffect.emitted,ability]
  case Triggered trigger =>
    cases event : trigger.event <;> simp [TriggerEventEffect.emitted,ability,event,TriggerEventEffect.same]

def entries (dt : Array Bool 240#usize) (controller : Player) (ps : List Permanent) :=
  ps.flatMap (TriggerDeathStep.entries dt controller)

/-- Simultaneous capture and removal transfer each dying object's credits once.
This equality composes the event scan with the existing lethal-removal filter. -/
theorem partition (dt : Array Bool 240#usize) (controller : Player) (ps : List Permanent) :
    ((AdvancedDeaths.survivors dt ps).map CounterCapacity.board).sum +
      ((entries dt controller ps).map (fun entry => CounterCapacity.program entry.program)).sum =
        (ps.map CounterCapacity.board).sum := by
  induction ps with
  | nil => simp [AdvancedDeaths.survivors,entries]
  | cons p ps ih =>
    have head := entry_credit dt controller p
    simp only [entries,List.flatMap_cons,List.map_append,List.sum_append] at *
    simp only [AdvancedDeaths.survivors,List.filter_cons] at *
    cases dead : AdvancedDeaths.dead dt p <;> simp [dead] at head ⊢ <;> omega

#print axioms entry_credit
#print axioms partition
end
end CounterCreditDeaths
