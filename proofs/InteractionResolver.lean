import InteractionDamageComplete

open Aeneas Aeneas.Std mtg_engine

namespace InteractionResolver
open OpeningActions OpeningTransition

def CreatureResult (g : Game) (spell : StackSpell) (r : Game) : Prop :=
  ∃ (board : alloc.vec.Vec Permanent) (next : U8),
    next.val = g.next_id.val + 1 ∧
    board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val ++
      [⟨g.next_id, spell.card, false, true, 0#u16, spells.Temporary.NONE⟩] ∧
    r = {g with seats := g.seats.set (actorIndex spell.controller) {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board := board}, next_id := next}

def DamageResult (g r : Game) : Prop :=
  ∃ pruned, r = InteractionDamageResolution.finish pruned ∧
    pruned.active = g.active ∧ pruned.stack = g.stack ∧
    pruned.mana = g.mana ∧ pruned.priority = g.priority ∧
    (∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
      AdvancedDeaths.dead (Array.repeat 80#usize false) p = false)

def ResultSpec (g : Game) (spell : StackSpell) (r : Game) : Prop :=
  match (Mana.facts spell.card).ability with
  | .Damage _ _ => DamageResult g r
  | _ => CreatureResult g spell r

/-- The legacy catalog prefix contains no executable program instructions. -/
theorem legacy_not_program (c : cards.Card) (hc : c.val < 37) (program : spells.Program) :
    (Mana.facts c).ability ≠ .Spell program := by
  have all : ∀ i : Fin 37, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
      f.ability ≠ .Spell program := by
    intro i f hf
    fin_cases i <;> simp [cards.Card.facts, cards.CATALOG, Array.index_usize] at hf <;>
      subst f <;> simp
  exact all ⟨c.val,hc⟩ (Mana.facts c) (Mana.catalog_facts_refines c (by omega))

/-- One runtime resolver contract covers both creature and damage stack
    objects. All premises concern the input state, never an assumed successful
    helper output. Initialization/preservation of these premises is separate. -/
@[step] theorem resolves (g : Game) (spell : StackSpell)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 37)
    (hd : ∀ first second, (Mana.facts spell.card).ability = .Damage first second →
      InteractionEffects.Ready g (first.val + second.val))
    (hg : ∀ i : Fin 2, g.seats[i.val].graveyard.length < 40)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max)
    (hi : g.next_id.val < 255)
    (hcs : g.combat.length ≤ 40)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell g spell ⦃ r => ResultSpec g spell r ⦄ := by
  classical
  by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
  · obtain ⟨first, second, hab⟩ := damage
    simpa only [ResultSpec, hab, DamageResult] using
      InteractionDamageComplete.resolves g spell first second ordinary hc hab (hd first second hab) hg hcs hblocks
  · have hv : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second := by
      intro first second he
      exact damage ⟨first, second, he⟩
    have he := InteractionResolution.creature_resolves g spell ordinary (by omega) hv (legacy_not_program spell.card hc) hb hi
    have spec : ∀ r, CreatureResult g spell r → ResultSpec g spell r := by
      intro r hr
      unfold ResultSpec
      cases hab : (Mana.facts spell.card).ability
      case Damage first second => exact False.elim (hv first second hab)
      all_goals exact hr
    exact WP.spec_mono he spec

end InteractionResolver
