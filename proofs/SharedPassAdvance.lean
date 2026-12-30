import SharedActionNormalize

open Aeneas Aeneas.Std mtg_engine
namespace SharedPassAdvance
open OpeningTransition OpeningActions InteractionPriority
noncomputable section

@[step] theorem advances (g : Game) (actions : alloc.vec.Vec Action) (Q : Game → Prop)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : g.stack.length = 0)
    (hr : ∀ pool : interaction.ManaPool,
      InteractionMana.amounts pool = List.replicate 6 0 →
      Game.advance_priority_window {g with actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active, passed := false}}
        ⦃ r => Q (SharedActionNormalize.state r) ⦄) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Q r.2 ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact,
    alloc.vec.Vec.is_empty, pass_refines]
  have he : same g.actor g.priority.holder = true := by rw [hh]; cases g.actor <;> rfl
  simp only [InteractionPriority.pass, he, hp, hs, decide_true, ↓reduceIte]
  step with InteractionMana.empty_refines as ⟨pool, hpool⟩
  have hadvance := hr pool hpool
  simp only [ho] at hadvance
  step with hadvance as ⟨advanced, hadvanced⟩
  apply WP.spec_mono (SharedActionNormalize.applies advanced)
  rintro r ⟨ok,state⟩
  exact ⟨ok,by rw [state]; exact hadvanced⟩

#print axioms advances
end
end SharedPassAdvance
