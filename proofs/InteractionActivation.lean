import InteractionManaMenu
import InteractionPriority

open Aeneas Aeneas.Std mtg_engine

namespace InteractionActivation
open OpeningTransition OpeningActions InteractionManaMenu

def seat (g : Game) : Seat := g.seats.val[(actorIndex g.actor).val]'(by have := actor_index_bound g.actor; scalar_tac)
def pool (g : Game) : interaction.ManaPool := TwoDeck.atPlayer g.mana (TwoDeck.player g.actor)

/-- The immediate mana transition only taps the chosen source, adds one mana,
    and clears the consecutive-pass marker. In particular it never uses the
    stack or transfers priority. Conditions are discharged by menu/source proofs;
    their preservation throughout a complete game is a separate obligation. -/
theorem activates_catalog (g : Game) (id : U8) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hholder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.ActivateMana id ∈ actions.val)
    (hb : (seat g).board.length ≤ 40)
    (hc : ∀ p ∈ (seat g).board.val, p.card.val < 46)
    (hu : ∀ p ∈ (seat g).board.val, ∀ q ∈ (seat g).board.val, p.id = q.id → p = q)
    (hsource : Action.ActivateMana id ∈ menu (pool g) (seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r =>
      r.1 = .Ok () ∧ ∃ n p next,
        (seat g).board.val[n.val]? = some p ∧ p.id = id ∧
        InteractionMana.amounts next = (InteractionMana.amounts (pool g)).set
          (kind p.card).val ((InteractionMana.amounts (pool g))[(kind p.card).val]! + 1) ∧
        r.2 = {g with
          seats := g.seats.set (actorIndex g.actor)
            {seat g with board := (seat g).board.set n {p with tapped := true}}
          mana := g.mana.set (actorIndex g.actor) next
          priority := {g.priority with passed := false}} ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact]
  have ha := actor_index_bound g.actor
  step with selected_source g.seats (actorIndex g.actor) ha (pool g) id hb hu hsource as ⟨n, p, hp, hid, hav⟩
  have hnlt : n.val < (seat g).board.val.length := by
    exact (List.getElem?_eq_some_iff.mp hp).1
  step as ⟨s, hs⟩
  have hseat : s = seat g := hs
  subst s
  step as ⟨q, hq⟩
  have hqp : q = p := hq.trans (List.getElem?_eq_some_iff.mp hp).2
  rw [hqp]
  have hcard := hc p (List.mem_of_getElem? hp)
  rw [kind_catalog_refines p.card hcard]
  simp only [bind_ok]
  step as ⟨mp, hmp⟩
  have hpool : mp = pool g := by
    cases hact : g.actor <;> simpa [pool, actorIndex, TwoDeck.atPlayer, TwoDeck.player, hact] using hmp
  rw [hpool]
  step with InteractionMana.add_refines (pool g) (kind p.card) 1#u16 as ⟨added, hadd⟩
  have hk : (kind p.card).val < 6 := by
    unfold kind; cases (Mana.facts p.card).color <;> decide +kernel
  have hroom : (InteractionMana.amounts (pool g))[(kind p.card).val]! + (1#u16).val ≤ 65535 := by
    have := hav.2.2
    change _ + 1 ≤ 65535
    omega
  rw [if_pos ⟨hk, hroom⟩] at hadd
  obtain ⟨next, rfl, hnext⟩ := hadd
  simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
  step as ⟨mana, hmval⟩
  step as ⟨s, back, hsback, hback⟩
  step as ⟨q, backBoard, hboardback, hbackBoard⟩
  rw [InteractionPriority.acted_refines]
  have hsame : InteractionPriority.same g.actor g.priority.holder = true := by
    rw [hholder]; cases g.actor <;> rfl
  rw [if_pos hsame]
  simp only [bind_ok]
  change WP.spec (Result.ok _) _
  rw [WP.spec_ok]

  refine ⟨rfl, n, p, next, hp, hid, ?_, ?_⟩
  · simpa using hnext
  · subst s
    have hqfinal : q = p := hboardback.trans (List.getElem?_eq_some_iff.mp hp).2
    rw [hback, hbackBoard, hmval, hqfinal]
    rfl

theorem activates (g : Game) (id : U8) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hholder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.ActivateMana id ∈ actions.val)
    (hb : (seat g).board.length ≤ 40)
    (hc : ∀ p ∈ (seat g).board.val, p.card.val < 34)
    (hu : ∀ p ∈ (seat g).board.val, ∀ q ∈ (seat g).board.val, p.id = q.id → p = q)
    (hsource : Action.ActivateMana id ∈ menu (pool g) (seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r =>
      r.1 = .Ok () ∧ ∃ n p next,
        (seat g).board.val[n.val]? = some p ∧ p.id = id ∧
        InteractionMana.amounts next = (InteractionMana.amounts (pool g)).set
          (kind p.card).val ((InteractionMana.amounts (pool g))[(kind p.card).val]! + 1) ∧
        r.2 = {g with
          seats := g.seats.set (actorIndex g.actor)
            {seat g with board := (seat g).board.set n {p with tapped := true}}
          mana := g.mana.set (actorIndex g.actor) next
          priority := {g.priority with passed := false}} ⦄ := by
  apply activates_catalog g id actions ho hholder hmenu hm hb _ hu hsource
  intro p hp; have h := hc p hp; omega

end InteractionActivation
