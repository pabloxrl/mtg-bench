import InteractionActivation
import SharedActivationIndex

open Aeneas Aeneas.Std mtg_engine
namespace SharedManaExecution
open OpeningTransition OpeningActions InteractionManaMenu InteractionActivation

@[step] theorem selected_source (seats : Array Seat 2#usize) (actor : Usize)
    (ha : actor.val < 2) (pool : interaction.ManaPool) (id : U8)
    (hb : (seats.val[actor.val]'(by scalar_tac)).board.length ≤ 240)
    (hu : ∀ p ∈ (seats.val[actor.val]'(by scalar_tac)).board.val,
      ∀ q ∈ (seats.val[actor.val]'(by scalar_tac)).board.val, p.id = q.id → p = q)
    (hm : Action.ActivateMana id ∈ menu pool (seats.val[actor.val]'(by scalar_tac)).board.val) :
    Game.apply_loop2 seats actor id 0#usize ⦃ r =>
      ∃ p, (seats.val[actor.val]'(by scalar_tac)).board.val[r.val]? = some p ∧
        p.id = id ∧ available pool p ⦄ := by
  obtain ⟨p, hp, hid, hav⟩ := (menu_membership _ _ _).mp hm
  apply WP.spec_mono (SharedActivationIndex.mana_source_index seats actor ha id hb ⟨p, hp, hid⟩)
  intro r hr
  let q := (seats.val[actor.val]'(by scalar_tac)).board.val[r.val]'hr.1
  have hq : q.id = id := by
    simpa [List.getElem?_eq_getElem hr.1, q] using hr.2
  have he : q = p := hu q (List.getElem_mem _) p hp (hq.trans hid.symm)
  refine ⟨p, ?_, hid, hav⟩
  simpa only [List.getElem?_eq_getElem hr.1] using congrArg some he

@[step] theorem activates (g : Game) (id : U8) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hholder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.ActivateMana id ∈ actions.val)
    (hb : (seat g).board.length ≤ 240)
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
  have ht := TriggerMenu.ordinary_empty g actions (.ActivateMana id) ho hmenu hm
    (by simp [TriggerMenu.PlacementChoice])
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
  step as ⟨mp, hmp⟩
  have hpool : mp = pool g := by
    cases hact : g.actor <;> simpa [pool, actorIndex, TwoDeck.atPlayer, TwoDeck.player, hact] using hmp
  rw [hpool]
  step with basic_source_paid p (pool g) hav as ⟨paid, next, hpaid, hnext⟩
  rw [hpaid]
  simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
  step as ⟨mana, manaBack, hmana, hmval⟩
  step as ⟨s, back, hsback, hback⟩
  step as ⟨q, backBoard, hboardback, hbackBoard⟩
  rw [InteractionPriority.acted_refines]
  have hsame : InteractionPriority.same g.actor g.priority.holder = true := by
    rw [hholder]; cases g.actor <;> rfl
  rw [if_pos hsame]
  simp only [bind_ok, Option.isNone_none, ↓reduceIte, TriggerPlacement.empty_actor_eq _ ht]
  change WP.spec (Result.ok _) _
  rw [WP.spec_ok]

  refine ⟨rfl, n, p, next, hp, hid, ?_, ?_⟩
  · simpa using hnext
  · subst s
    have hqfinal : q = p := hboardback.trans (List.getElem?_eq_some_iff.mp hp).2
    rw [hback, hbackBoard, hmval, hqfinal]
    rfl

#print axioms activates
end SharedManaExecution
