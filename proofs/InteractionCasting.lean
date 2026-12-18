import InteractionActivation
import CardMoves

open Aeneas Aeneas.Std mtg_engine

namespace InteractionCasting
open OpeningTransition OpeningActions InteractionActivation

/-- The expanded internal fixture reads the same immutable extracted catalog. -/
theorem catalog_facts (c : cards.Card) (hc : c.val < 37) :
    cards.Card.facts c = .ok (Mana.facts c) := by
  simp [cards.Card.facts, Array.index_usize, Mana.facts, hc, cards.CATALOG]

/-- A legal targeted cast commits payment and chosen targets atomically to the
    stack. It does not resolve, advance the turn or transfer priority. -/
theorem targeted_cast (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (targets : Targets) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hholder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastTargeted hand payment targets ∈ actions.val)
    (hh : (seat g).hand.length ≤ 40) (hi : hand.val < (seat g).hand.length)
    (hc : ((seat g).hand.val[hand.val]'hi).val < 37)
    (hs : g.stack.length ≤ 80)
    (hpay : interaction.ManaPool.pay (pool g)
      (Mana.facts ((seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ∃ remaining stack,
        remaining.val = (seat g).hand.val.eraseIdx hand.val ∧
        stack.val = g.stack.val ++ [{card := ((seat g).hand.val[hand.val]'hi), controller := g.actor, targets := targets}] ∧
        r.2 = {g with
          seats := g.seats.set (actorIndex g.actor) {seat g with hand := remaining}
          mana := g.mana.set (actorIndex g.actor) next
          stack := stack
          priority := {g.priority with passed := false}} ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact]
  have ha := actor_index_bound g.actor
  step as ⟨s, hs⟩
  have hseat : s = seat g := hs
  step as ⟨c, hcard⟩
  have he : c = (seat g).hand.val[hand.val]'hi := by
    subst s
    exact hcard
  step as ⟨mp, hmp⟩
  have hpool : mp = pool g := by
    cases hact : g.actor <;> simpa [pool, actorIndex, TwoDeck.atPlayer, TwoDeck.player, hact] using hmp
  rw [catalog_facts c (by simpa only [he] using hc)]
  simp only [bind_ok]
  rw [hpool, he, hpay]
  simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
  step as ⟨mana, hmval⟩
  step as ⟨s2, back, hs2, hback⟩
  have hs2seat : s2 = seat g := hs2
  step with CardMoves.remove_spec s2.hand hand (by simpa only [hs2seat] using hi)
    (by simpa only [hs2seat] using hh) as ⟨removed, remaining, hremoved, hremaining⟩
  step as ⟨stack, hstack⟩
  rw [InteractionPriority.acted_refines]
  have hsame : InteractionPriority.same g.actor g.priority.holder = true := by
    rw [hholder]; cases g.actor <;> rfl
  rw [if_pos hsame]
  simp only [bind_ok]
  change WP.spec (Result.ok _) _
  rw [WP.spec_ok]
  refine ⟨rfl, remaining, stack, ?_, hstack, ?_⟩
  · simpa only [hs2seat] using hremaining
  · rw [hback, hmval, hs2seat]

/-- Creature casting also commits to the stack rather than entering the battlefield. -/
theorem creature_cast (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hholder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastPaid hand payment ∈ actions.val)
    (hh : (seat g).hand.length ≤ 40) (hi : hand.val < (seat g).hand.length)
    (hc : ((seat g).hand.val[hand.val]'hi).val < 37)
    (hs : g.stack.length ≤ 80)
    (hpay : interaction.ManaPool.pay (pool g)
      (Mana.facts ((seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r =>
      r.1 = .Ok () ∧ ∃ remaining stack,
        remaining.val = (seat g).hand.val.eraseIdx hand.val ∧
        stack.val = g.stack.val ++ [{card := ((seat g).hand.val[hand.val]'hi), controller := g.actor, targets := Targets.None}] ∧
        r.2 = {g with
          seats := g.seats.set (actorIndex g.actor) {seat g with hand := remaining}
          mana := g.mana.set (actorIndex g.actor) next
          stack := stack
          priority := {g.priority with passed := false}} ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact]
  have ha := actor_index_bound g.actor
  step as ⟨s, hs⟩
  have hseat : s = seat g := hs
  step as ⟨c, hcard⟩
  have he : c = (seat g).hand.val[hand.val]'hi := by
    subst s
    exact hcard
  step as ⟨mp, hmp⟩
  have hpool : mp = pool g := by
    cases hact : g.actor <;> simpa [pool, actorIndex, TwoDeck.atPlayer, TwoDeck.player, hact] using hmp
  rw [catalog_facts c (by simpa only [he] using hc)]
  simp only [bind_ok]
  rw [hpool, he, hpay]
  simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
  step as ⟨mana, hmval⟩
  step as ⟨s2, back, hs2, hback⟩
  have hs2seat : s2 = seat g := hs2
  step with CardMoves.remove_spec s2.hand hand (by simpa only [hs2seat] using hi)
    (by simpa only [hs2seat] using hh) as ⟨removed, remaining, hremoved, hremaining⟩
  step as ⟨stack, hstack⟩
  rw [InteractionPriority.acted_refines]
  have hsame : InteractionPriority.same g.actor g.priority.holder = true := by
    rw [hholder]; cases g.actor <;> rfl
  rw [if_pos hsame]
  simp only [bind_ok]
  change WP.spec (Result.ok _) _
  rw [WP.spec_ok]
  refine ⟨rfl, remaining, stack, ?_, hstack, ?_⟩
  · simpa only [hs2seat] using hremaining
  · rw [hback, hmval, hs2seat]

/-- Rejected complete actions preserve the entire game, including pools and
    announced targets. This applies in every phase, not only opening play. -/
theorem rejected_unchanged (g : Game) (action : Action) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : action ∉ actions.val) :
    Game.apply g g.actor action = .ok (.Err (.IllegalAction action g.phase), g) := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp [hm]

end InteractionCasting
