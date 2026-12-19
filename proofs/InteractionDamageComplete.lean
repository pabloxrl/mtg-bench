import InteractionEffects
import InteractionResolutionState

open Aeneas Aeneas.Std mtg_engine

namespace InteractionDamageComplete
open InteractionEffects InteractionResolutionState OpeningActions OpeningTransition

theorem push_domain (s : Seat) (h : SeatDomain s) (card : cards.Card)
    (hg : s.graveyard.length < 40) (grave : alloc.vec.Vec cards.Card)
    (he : grave.val = s.graveyard.val ++ [card]) :
    SeatDomain {s with graveyard := grave} := by
  refine ⟨h.board, ?_, h.cards, h.ids, h.unique⟩
  change grave.val.length ≤ 40
  rw [he, List.length_append, List.length_singleton]
  change s.graveyard.val.length < 40 at hg
  omega

/-- Actual damage-spell resolution from initial structural conditions. The
    effect execution, intermediate domains, lethal removals and combat pruning
    are checked, rather than supplied as result assumptions. Reachability of
    the initial conditions remains a separate whole-game obligation. -/
@[step] theorem resolves (g : Game) (spell : StackSpell) (first second : U16)
    (hc : spell.card.val < 37)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (hd : Ready g (first.val + second.val))
    (hg : ∀ i : Fin 2, g.seats[i.val].graveyard.length < 40)
    (hcs : g.combat.length ≤ 40)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell g spell ⦃ r => ∃ pruned,
      r = InteractionDamageResolution.finish pruned ∧
      pruned.active = g.active ∧ pruned.stack = g.stack ∧
      pruned.mana = g.mana ∧ pruned.priority = g.priority ∧
      (∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
        AdvancedDeaths.dead (Array.repeat 80#usize false) p = false) ⦄ := by
  obtain ⟨after, he, effect, ready⟩ := exact_result _ _ (effects g spell.targets first second hd)
  have frame := effects_frame g after spell.targets first second effect
  have graves : ∀ i : Fin 2, after.seats[i.val].graveyard.length < 40 := by
    intro i
    rw [(frame.2 i).2.2]
    exact hg i
  have domains : ∀ i : Fin 2, SeatDomain after.seats[i.val] := by
    intro i
    have d := ready i
    exact ⟨d.bound, by have := graves i; omega, d.cards, d.ids, d.unique⟩
  have big : 40 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  have capacity : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < Usize.max := by
    cases hp : spell.controller
    · have h := graves 0
      simp only [hp, TwoDeck.player, TwoDeck.atPlayer]
      exact lt_of_lt_of_le h big
    · have h := graves 1
      simp only [hp, TwoDeck.player, TwoDeck.atPlayer]
      exact lt_of_lt_of_le h big
  have postdomains : ∀ grave : alloc.vec.Vec cards.Card,
      grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] →
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      SeatDomain seated.val[0] ∧ SeatDomain seated.val[1] := by
    intro grave hgrave
    cases hp : spell.controller
    · have hpushed := push_domain after.seats[0] (domains 0) spell.card (graves 0) grave
        (by simpa [hp, TwoDeck.atPlayer, TwoDeck.player] using hgrave)
      simpa [hp, actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq] using And.intro hpushed (domains 1)
    · have hpushed := push_domain after.seats[1] (domains 1) spell.card (graves 1) grave
        (by simpa [hp, TwoDeck.atPlayer, TwoDeck.player] using hgrave)
      simpa [hp, actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq] using And.intro (domains 0) hpushed
  have combat : after.combat = g.combat := by
    have h := congrArg Game.combat frame.1
    exact h
  have active : after.active = g.active := by
    have h := congrArg Game.active frame.1
    exact h
  have stack : after.stack = g.stack := by
    have h := congrArg Game.stack frame.1
    exact h
  have mana : after.mana = g.mana := by
    have h := congrArg Game.mana frame.1
    exact h
  have priority : after.priority = g.priority := by
    have h := congrArg Game.priority frame.1
    exact h
  step with InteractionResolutionState.resolves g after spell first second hc hab he capacity postdomains
    (by simpa [combat] using hcs) (by simpa [combat] using hblocks)
    as ⟨r, pruned, hr, ha, hs, hm, hp, stable⟩
  exact ⟨pruned, hr, ha.trans active, hs.trans stack, hm.trans mana, hp.trans priority, stable⟩

end InteractionDamageComplete
