import InteractionCasting
import TriggerCatalog
import TriggerEventEffect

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
          [⟨g.next_id, spell.card, none, false, true, 0#u16, 0#u16, spells.Temporary.NONE⟩] ∧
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
    rw [TriggerCatalog.capture_unchanged _ _ _ _ _ hc]
    simp only [bind_ok]
    step as ⟨next, hnext⟩
    refine ⟨board, next, hnext, hboard, ?_⟩
    simp only [hback]

/-- Expanded creature resolution allocates one physical object and captures its
ETB event before returning. Captured ownership and program survive the source. -/
@[step] theorem creature_resolves_expanded (g : Game) (spell : StackSpell)
    (ordinary : spell.ability = none) (hc : spell.card.val < 60)
    (hv : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second)
    (hprogram : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max)
    (hi : g.next_id.val < 255) (room : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell g spell ⦃ r =>
      ∃ (board : alloc.vec.Vec Permanent) (next : U8) (batch : triggers.Batch),
        next.val = g.next_id.val + 1 ∧
        board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val ++
          [⟨g.next_id,spell.card,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩] ∧
        batch.pending.val = g.triggers.pending.val ++
          TriggerEventEffect.emitted spell.card spell.controller g.next_id .EntersBattlefield ∧
        batch.active = (if (TriggerEventEffect.emitted spell.card spell.controller g.next_id .EntersBattlefield).isEmpty
          then g.triggers.active else g.active) ∧
        r = {g with
          seats := g.seats.set (actorIndex spell.controller)
            {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board := board}
          next_id := next
          triggers := batch} ⦄ := by
  unfold Game.resolve_spell
  simp only [ordinary]
  rw [player_index_exact, Mana.expanded_facts_refines spell.card hc]
  simp only [bind_ok]
  cases hab : (Mana.facts spell.card).ability
  case Damage first second => exact False.elim (hv first second hab)
  case Spell program => exact False.elim (hprogram program hab)
  all_goals
    have ha := actor_index_bound spell.controller
    step as ⟨seat,back,hseat,hback⟩
    have same : seat = TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) := by
      cases player : spell.controller <;> simpa [actorIndex,TwoDeck.atPlayer,TwoDeck.player,player] using hseat
    rw [same]
    step as ⟨board,hboard⟩
    step with TriggerEventEffect.capture
      {g with seats := back {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board := board}} spell.controller g.next_id spell.card .EntersBattlefield hc room
      as ⟨after,batch,result,pending,active⟩
    rw [result]
    step as ⟨next,hnext⟩
    refine ⟨board,next,batch,hnext,hboard,?_,?_,?_⟩ <;> simp_all

#print axioms creature_resolves_expanded
end InteractionResolution
