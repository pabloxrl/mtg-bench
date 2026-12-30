import SharedOrdinaryPost
import InteractionDamageResolution

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageResolution
open OpeningTransition OpeningActions InteractionDamageResolution

/-- The prior compact damage encoding executes the shared Rust instructions
and shared death capture over expanded boards, retaining exact cleanup state. -/
@[step] theorem resolves (g after : Game) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 60)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (he : effects g spell.targets first second = .ok after)
    (hg : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < Usize.max)
    (grave : alloc.vec.Vec cards.Card)
    (hgrave : grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card])
    (cleared pruned : Game)
    (hpost :
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      let zero := Array.repeat 240#usize false
      triggers.Game.remove_lethal_with_triggers {after with seats := seated} zero = .ok cleared ∧
        Game.surviving_combat cleared = .ok pruned) :
    Game.resolve_spell g spell ⦃ r => r = finish pruned ⦄ := by
  unfold Game.resolve_spell
  simp only [ordinary]
  rw [player_index_exact, Mana.expanded_facts_refines spell.card hc]
  simp only [bind_ok, hab]
  rw [instructions g spell first second]
  change (do
    let after ← effects g spell.targets first second
    _) ⦃ r => r = finish pruned ⦄
  rw [he]
  simp only [bind_ok]
  have ha := actor_index_bound spell.controller
  step as ⟨seat, back, hs, hback⟩
  have hseat : seat = TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) := by
    cases hp : spell.controller <;> simpa [actorIndex, TwoDeck.atPlayer, TwoDeck.player, hp] using hs
  rw [hseat]
  step as ⟨actual, hactual⟩
  have hsame : actual = grave := (alloc.vec.Vec.eq_iff _ _).mpr (hactual.trans hgrave.symm)
  simp only [hsame, hback]
  obtain ⟨removes,hp⟩ := hpost
  rw [removes]
  simp only [bind_ok]
  rw [hp]
  simp only [bind_ok]
  step as ⟨s0, hs0⟩
  rw [hs0]
  by_cases h0z : pruned.seats.val[0].life = 0#u16
  · simp only [h0z, ↓reduceIte]
    step as ⟨s1, hs1⟩
    rw [hs1]
    by_cases h1z : pruned.seats.val[1].life = 0#u16 <;>
      simp [h0z, h1z, finish]
  · simp only [h0z, ↓reduceIte]
    step as ⟨s1, hs1⟩
    rw [hs1]
    by_cases h1z : pruned.seats.val[1].life = 0#u16 <;>
      simp [h0z, h1z, finish]

#print axioms resolves
end SharedDamageResolution
