import CombatResolution

open Aeneas Aeneas.Std mtg_engine

namespace CombatFinish
open CombatSnapshot CombatResolution

def Advance (g r : Game) : Prop :=
  (CombatPending.Next g none ∧ Effect g r) ∨
  (∃ i, CombatPending.Next g (some i) ∧ r = g)

@[step] theorem advance (g : Game) (h : Domain g) :
    Game.advance_damage g ⦃ r => Advance g r ⦄ := by
  classical
  by_cases hn : CombatPending.Next g none
  · apply WP.spec_mono (resolve g h hn)
    intro r hr
    exact Or.inl ⟨hn,hr⟩
  · unfold Game.advance_damage
    step with CombatPending.pending_domain h.toDomain as ⟨pending,hpending⟩
    cases pending with
    | none => exact False.elim (hn hpending)
    | some i =>
      simp only [core.option.Option.is_some, Option.isSome, ↓reduceIte, WP.spec_ok]
      exact Or.inr ⟨i,hpending,rfl⟩

@[step] theorem finish_blocks {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧
      Advance {g with phase := .Damage, actor := g.active} r.2 ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with CombatAPI.block_domain_menu g (CombatInvariant.block_domain h hp ho) as ⟨actions,ha⟩
  rw [OpeningActions.contains_refines]
  have hm : Action.FinishBlocks ∈ actions.val := by simp [ha, CombatAPI.blockMenu]
  simp only [alloc.vec.Vec.deref, Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok]
  rw [Foundation.player_index_refines]
  simp only [bind_ok]
  rw [← ho]
  step with advance {g with phase := .Damage, actor := g.active} ((domain h).phase_actor .Damage g.active)
  simp_all

end CombatFinish
