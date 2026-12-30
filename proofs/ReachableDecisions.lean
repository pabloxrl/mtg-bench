import Composition
import CombatAttackComplete
import CombatBlockComplete
import CombatAllocationComplete

open Aeneas Aeneas.Std mtg_engine

namespace ReachableDecisions

/-- Every complete optional attack declaration is realizable after any reachable
history. Eligibility is a constraint on the requested decision; state validity
is supplied by initialization and preservation, not by the caller. -/
theorem attacks (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ ids : List U8, ids.Nodup → CombatAttackComplete.EligibleIDs g ids →
        g.phase = .Attack → g.priority_point = none → g.outcome = none →
        CombatReach.Reach Game.apply (ids.length+1) g (fun after =>
          CombatAttackComplete.Declared g ids after) ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy xs)
  rintro g ⟨initial,hi,hh,hg⟩ ids hn he hp point ho
  apply CombatReach.mono (CombatAttackComplete.complete hg hp point ho ids hn he)
  intro after h; exact h.2

/-- Every legal block mapping, including no blockers and multiple blockers on
one attacker, is realizable and followed by the explicit post-blockers response window. -/
theorem blocks (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ choices, CombatBlockComplete.Legal g choices →
        g.phase = .Block → g.priority_point = none → g.outcome = none →
        CombatReach.Reach Game.apply (choices.length+1) g (fun after =>
          ∃ declared : Game, declared.phase = .Block ∧
            (CombatBlockComplete.pairs declared.combat.val).Perm
              (CombatBlockComplete.pairs g.combat.val ++ choices) ∧
            CombatFinish.Started declared after) ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy xs)
  rintro g ⟨initial,hi,hh,hg⟩ choices hl hp point ho
  apply CombatReach.mono (CombatBlockComplete.complete_finish hg hp point ho choices hl)
  rintro after ⟨_,declared,_,hp,he,ha⟩
  exact ⟨declared,hp,he,ha⟩

/-- Complete natural-number damage distributions are realizable from every
reachable completed block declaration. The bound is deck-derived, and no lethal
first order or upper bound by blocker toughness is imposed on the distribution. -/
theorem allocations (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ plan, CombatAllocationPlan.LegalPlan (OpeningRound.get decks) plan →
        g.phase = .Block → g.priority_point = none → g.outcome = none →
        CombatReach.Bounded Game.apply 411 g
          (fun r => CombatAllocationPlan.Finished g plan r ∧ r.phase = .Main2) ⦄ := by
  apply WP.spec_mono (ActivatedPendingReplay.initialized seed decks legacy xs)
  rintro g hg target ht hp point ho
  apply CombatReach.bounded_mono (CombatAllocationPlan.finish_complete hg hp point ((hg.1 ho).flow.compatible.closed point (Or.inr (Or.inl hp))) ho target ht)
  intro after h; exact h.2

end ReachableDecisions
