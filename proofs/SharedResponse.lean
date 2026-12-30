import SharedExactState
import SharedFirstWindow

open Aeneas Aeneas.Std mtg_engine
namespace SharedResponse

/-- Resolving any admitted response preserves the initialized object/resource
invariants and the same normal-damage window. Combat readiness is tracked
separately; this theorem does not assume it follows merely from life bounds. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedExactState.Core decks g)
    (bounded : SharedExactClock.WindowValid g)
    (point : g.priority_point = some .AfterFirstDamage)
    (phase : g.phase = .Damage) (first : g.first_damage_step = false)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      SharedExactState.Core decks r ∧ SharedExactClock.WindowValid r ∧
      r.priority_point = some .AfterFirstDamage ∧ r.phase = .Damage ∧ r.first_damage_step = false ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedExactState.resolves decks g rest spell top before combat blockers)
    (SharedLifeResolution.retained_clock decks g rest spell top before.toState bounded combat blockers))
  exact fun r h => ⟨h.1,h.2.2,SharedLifeResolution.first_window g r h.2.1 point phase first⟩

#print axioms resolves
end SharedResponse
