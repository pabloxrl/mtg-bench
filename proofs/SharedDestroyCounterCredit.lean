import SharedDestroy
import CounterCreditRemoval

open Aeneas Aeneas.Std mtg_engine
namespace SharedDestroyCounterCredit
open SharedDestroyScan
noncomputable section

/-- The selected physical source transfers only its own latent death credits;
tokens have none, regardless of their origin card. -/
theorem entry_credit (controller : Player) (p : Permanent) :
    ((if p.token.isNone then TriggerEventEffect.emitted p.card controller p.id .Dies else []).map
      (fun entry => CounterCapacity.program entry.program)).sum = CounterCapacity.board p := by
  cases token : p.token
  · simp only [token,Option.isNone_none,↓reduceIte,CounterCapacity.board,Option.isSome_none,Bool.false_eq_true]
    cases ability : (Mana.facts p.card).ability
    all_goals try simp [TriggerEventEffect.emitted,ability]
    case Triggered trigger =>
      cases event : trigger.event <;> simp [TriggerEventEffect.emitted,ability,event,TriggerEventEffect.same]
  · simp [token,CounterCapacity.board]

theorem partition (id : U8) (controller : Player) (ps : List Permanent) :
    ((SpellDestroy.retained id ps).map CounterCapacity.board).sum +
      ((entries id controller ps).map (fun entry => CounterCapacity.program entry.program)).sum =
        (ps.map CounterCapacity.board).sum := by
  induction ps with
  | nil => simp [SpellDestroy.retained,entries]
  | cons p ps ih =>
    have head := entry_credit controller p
    by_cases hit : p.id = id
    · simp [SpellDestroy.retained,entries,hit] at ih ⊢
      cases token : p.token <;> simp [token,hit] at head ⊢ <;> omega
    · simp [SpellDestroy.retained,entries,hit] at ih ⊢
      omega

/-- Full actual destruction preserves counter credits by moving latent
source credits to the captured batch before removing the source object. -/
theorem credits (g after : Game) (id : U8) (effect : SharedDestroy.Destroyed g id after) :
    CounterCapacity.remaining after = CounterCapacity.remaining g ∧ CounterCapacity.used after ≤ CounterCapacity.used g := by
  obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,pending,rfl⟩ := effect
  have one := partition id .One g.seats.val[0].board.val
  have two := partition id .Two g.seats.val[1].board.val
  constructor
  · simp [CounterCapacity.remaining,CounterCapacity.seat,SpellDestroy.update,SpellDestroy.seatAt,
      Array.set_val_eq,h0.2,h1.2,pending,List.map_append,List.sum_append]
    omega
  · have zero := CounterCreditRemoval.filtered g.seats.val[0].board.val (fun p => !(p.id == id))
    have first := CounterCreditRemoval.filtered g.seats.val[1].board.val (fun p => !(p.id == id))
    simp [CounterCapacity.used,SpellDestroy.update,SpellDestroy.seatAt,
      Array.set_val_eq,h0.2,h1.2,SpellDestroy.retained]
    omega

@[step] theorem preserves (g : Game) (id : U8) (budget : CounterCapacity.Budget g)
    (hb : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240)
    (hg : ∀ i : Fin 2, g.seats.val[i.val].graveyard.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 60)
    (room : g.triggers.pending.length + g.seats.val[0].board.length + g.seats.val[1].board.length < Usize.max) :
    spells.Game.destroy_target g id ⦃ r => SharedDestroy.Destroyed g id r ∧ CounterCapacity.Budget r ⦄ := by
  apply WP.spec_mono (SharedDestroy.destroy g id hb hg hc room)
  intro r effect
  have frame := credits g r id effect
  refine ⟨effect,?_⟩
  unfold CounterCapacity.Budget at budget ⊢
  omega

#print axioms partition
#print axioms credits
#print axioms preserves
end
end SharedDestroyCounterCredit
