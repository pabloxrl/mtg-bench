import InteractionActivation
import TriggerMenu

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedExecution
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

/-- Both action forms select by the same runtime object-identity loop. -/
theorem index_same (seats : Array Seat 2#usize) (actor : Usize) (id : U8) (i : Usize) :
    Game.apply_loop3 seats actor id i = Game.apply_loop2 seats actor id i := rfl

/-- A mana effect leaves the stack alone; other effects append a snapshot. -/
def StackResult (g : Game) (p : Permanent) (targets : Targets)
    (effect : activated.Effect) (stack : alloc.vec.Vec StackSpell) : Prop :=
  match effect with
  | .Mana _ _ => stack = g.stack
  | .Program program => stack.val = g.stack.val ++
      [{ card := p.card, controller := g.actor, targets, ability := some (p.id, program) }]

/-- Actual activation commits only the prepared costs and stack payload. The
    accepted menu and payment premises are discharged separately by composition. -/
@[step] theorem activates (g : Game) (p : Permanent) (payment : interaction.ManaPool)
    (targets : Targets) (ability : activated.Ability) (source : activated.Source)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Activate p.id payment targets ∈ actions.val)
    (hb : (seat g).board.length ≤ 40) (member : p ∈ (seat g).board.val)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (ha : activated.Card.activation p.card = .ok (some ability))
    (hs : Permanent.activation_source p = .ok source)
    (hp : activated.Ability.prepare ability source (pool g) payment = .ok (some paid))
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ∃ n stack,
        (seat g).board.val[n.val]? = some p ∧ StackResult g p targets ability.effect stack ∧
        r.2 = {g with
          seats := g.seats.set (actorIndex g.actor)
            {seat g with board := (seat g).board.set n {p with tapped := paid.tapped}}
          mana := g.mana.set (actorIndex g.actor) paid.pool
          stack := stack, priority := {g.priority with passed := false}} ⦄ := by
  have placement := TriggerMenu.ordinary_actor_none g actions (.Activate p.id payment targets)
    ho hmenu hm (by simp [TriggerMenu.PlacementChoice])
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact]
  rw [index_same]
  step with mana_source_index g.seats (actorIndex g.actor) (actor_index_bound g.actor)
    p.id hb ⟨p,member,rfl⟩ as ⟨n, hn, hid⟩
  step as ⟨s, hs0⟩
  have heSeat : s = seat g := hs0
  subst s
  step as ⟨q, hq⟩
  have qid : q.id = p.id := by
    simpa [List.getElem?_eq_getElem hn, ← hq] using hid
  have same : q = p := unique q (by rw [hq]; exact List.getElem_mem _) p member qid
  have selected : (seat g).board.val[n.val]? = some p := by
    change ((g.seats.val[(actorIndex g.actor).val]'(by have := actor_index_bound g.actor; scalar_tac)).board.val)[n.val]? = some p
    rw [List.getElem?_eq_getElem hn, ← hq, same]
  rw [same, ha]
  simp only [core.option.Option.unwrap, Result.ofOption, bind_ok, hs]
  step as ⟨mp, hmp⟩
  have hpool : mp = pool g := by
    cases hact : g.actor <;> simpa [pool, actorIndex, TwoDeck.atPlayer, TwoDeck.player, hact] using hmp
  rw [hpool, hp]
  simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
  step as ⟨mana, manaBack, hmana, hmval⟩
  step as ⟨s, back, hsback, hback⟩
  step as ⟨q, backBoard, hboardback, hbackBoard⟩
  cases effect : ability.effect
  case Mana kind amount =>
    simp only [bind_ok]
    rw [InteractionPriority.acted_refines]
    have samePlayer : InteractionPriority.same g.actor g.priority.holder = true := by
      rw [holder]; cases g.actor <;> rfl
    simp only [samePlayer, ↓reduceIte, bind_ok, Option.isNone_none, placement, WP.spec_ok]
    change WP.spec (Result.ok _) _
    rw [WP.spec_ok]
    refine ⟨rfl,n,g.stack,selected,rfl,?_⟩
    subst s
    have sameQ : q = p := hboardback.trans (List.getElem?_eq_some_iff.mp selected).2
    rw [hback,hbackBoard,hmval,sameQ]
    rfl
  case Program program =>
    step as ⟨stack, hstack⟩
    rw [InteractionPriority.acted_refines]
    have samePlayer : InteractionPriority.same g.actor g.priority.holder = true := by
      rw [holder]; cases g.actor <;> rfl
    simp only [samePlayer, ↓reduceIte, bind_ok, Option.isNone_none, placement, WP.spec_ok]
    change WP.spec (Result.ok _) _
    rw [WP.spec_ok]
    refine ⟨rfl,n,stack,selected,hstack,?_⟩
    subst s
    have sameQ : q = p := hboardback.trans (List.getElem?_eq_some_iff.mp selected).2
    rw [hback,hbackBoard,hmval,sameQ]
    rfl

#print axioms activates
end ActivatedExecution
