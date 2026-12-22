import InteractionCasting

open Aeneas Aeneas.Std mtg_engine

namespace InteractionResolution
open OpeningTransition OpeningActions

/-- Resolving a creature creates its battlefield object under its controller,
    with fresh identity and summoning sickness; it does not transfer priority. -/
theorem creature_resolves (g : Game) (spell : StackSpell)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 52)
    (hv : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second)
    (hprogram : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max)
    (hi : g.next_id.val < 255) :
    Game.resolve_spell g spell ⦃ r =>
      ∃ (board : alloc.vec.Vec Permanent) (next : U8),
        next.val = g.next_id.val + 1 ∧
        board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val ++
          [⟨g.next_id, spell.card, false, true, 0#u16, spells.Temporary.NONE⟩] ∧
        r = {g with
          seats := g.seats.set (actorIndex spell.controller)
            {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board := board}
          next_id := next} ⦄ := by
  unfold Game.resolve_spell
  simp only [ordinary]
  rw [player_index_exact, InteractionCasting.catalog_facts spell.card (by omega)]
  simp only [bind_ok]
  cases hab : (Mana.facts spell.card).ability
  case Damage first second => exact False.elim (hv first second hab)
  case Spell program => exact False.elim (hprogram program hab)
  all_goals
    have ha := actor_index_bound spell.controller
    step as ⟨s, back, hs, hback⟩
    have hseat : s = TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) := by
      cases hp : spell.controller <;> simpa [actorIndex, TwoDeck.atPlayer, TwoDeck.player, hp] using hs
    rw [hseat]
    step as ⟨board, hboard⟩
    step as ⟨next, hnext⟩
    refine ⟨board, next, hnext, hboard, ?_⟩
    simp only [hback]

end InteractionResolution
