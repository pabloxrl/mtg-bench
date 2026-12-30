import InteractionLand
import InteractionManaInventory
import InteractionDiscard

open Aeneas Aeneas.Std mtg_engine
namespace InteractionObjectBudget
open OpeningTransition OpeningActions InteractionInventory InteractionActivation

/-- Legacy physical-object allocation budget. Token-producing programs require
    a separate weighted lifetime budget; this predicate does not claim their
    allocation or token disappearance preserves the physical-card argument. -/
def used (g : Game) : Nat :=
  g.seats[0].board.length + g.seats[0].graveyard.length +
  g.seats[1].board.length + g.seats[1].graveyard.length

def Budget (g : Game) : Prop := g.next_id.val ≤ used g

theorem capacity (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g) : g.next_id.val ≤ 80 := by
  have one := seat_total decks g h .One
  have two := seat_total decks g h .Two
  simp [TwoDeck.atPlayer, TwoDeck.player] at one two
  simp [Budget, used] at budget
  omega

theorem fresh_hand (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g)
    (i : Usize) (hi : i.val < (seat g).hand.length) : g.next_id.val < 80 := by
  have one := seat_total decks g h .One
  have two := seat_total decks g h .Two
  simp [TwoDeck.atPlayer, TwoDeck.player] at one two
  simp [Budget, used] at budget
  cases ha : g.actor <;> simp [seat, actorIndex, ha] at hi <;> omega

theorem fresh_stack (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g) (spell : StackSpell) (hm : spell ∈ g.stack.val) :
    g.next_id.val < 80 := by
  have one := seat_total decks g h .One
  have two := seat_total decks g h .Two
  have count := stack_partition g.stack.val
  have pos : 0 < g.stack.val.length := List.length_pos_of_mem hm
  simp [TwoDeck.atPlayer, TwoDeck.player] at one two
  simp [Budget, used] at budget
  omega

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Budget g := by
  unfold Budget
  rw [h.nextId]
  omega

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Budget g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact opening (OpeningRound.get decks) g h

/-- Deck conservation discharges allocation overflow for actual land plays;
    their allocation advances the used-card budget by exactly one. -/
@[step] theorem land (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g)
    (i : Usize) (actions : alloc.vec.Vec Action) (ho : g.outcome = none)
    (hholder : g.priority.holder = g.actor) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.PlayLand i ∈ actions.val) (hi : i.val < (seat g).hand.length) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Budget r.2 ⦄ := by
  have count := seat_total decks g h g.actor
  rw [actor_seat] at count
  have hh : (seat g).hand.length ≤ 40 := by omega
  have hb : (seat g).board.length ≤ 40 := by omega
  have cap := capacity decks g h budget
  apply WP.spec_mono (InteractionLand.plays g i actions ho hholder hmenu hm hh hi hb (by omega))
  intro r hr
  obtain ⟨hok, hand, board, next, hhand, hboard, hn, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  simp [Budget, used] at budget
  unfold Budget used
  have len : board.length = (seat g).board.length + 1 := by
    change board.val.length = (seat g).board.val.length + 1
    rw [hboard]; simp
  cases ha : g.actor <;>
    simp [actorIndex, seat, ha, Array.set_val_eq] at len ⊢ <;> omega

/-- Creature resolution allocates only after the LIFO pop. A card on that stack
    supplies the strict fresh-ID bound before allocation. -/
@[step] theorem creature (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hstack : g.stack.val = rest.val ++ [spell])
    (hv : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (hprogram : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program)
    (room : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget r ⦄ := by
  have hm : spell ∈ g.stack.val := by rw [hstack]; simp
  have cap := fresh_stack decks g h budget spell hm
  have hc := stack_supported decks g h spell hm
  have count := seat_total decks g h spell.controller
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  have hb : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max := by omega
  apply WP.spec_mono (InteractionResolution.creature_resolves_expanded (InteractionStack.popped g rest) spell ordinary hc hv hprogram hb (by simpa [InteractionStack.popped] using (show g.next_id.val < 255 by omega)) room)
  intro r hr
  obtain ⟨board, next, batch, hn, hboard, pending, active, he⟩ := hr
  rw [he]
  have len : board.length = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length + 1 := by
    change board.val.length = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val.length + 1
    rw [hboard]; simp [InteractionStack.popped]
  simp [Budget, used] at budget
  unfold Budget used
  cases hp : spell.controller <;>
    simp [InteractionStack.popped, actorIndex, TwoDeck.atPlayer, TwoDeck.player, hp, Array.set_val_eq] at len hn ⊢ <;> omega

@[step] theorem mana (g : Game) (budget : Budget g) (id : U8) (actions : alloc.vec.Vec Action)
    (empty : g.triggers.pending.val = [])
    (ho : g.outcome = none) (hholder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions) (hm : Action.ActivateMana id ∈ actions.val)
    (hb : (seat g).board.length ≤ 40)
    (hc : ∀ p ∈ (seat g).board.val, p.card.val < 34)
    (hu : ∀ p ∈ (seat g).board.val, ∀ q ∈ (seat g).board.val, p.id = q.id → p = q)
    (hsource : Action.ActivateMana id ∈ InteractionManaMenu.menu (pool g) (seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ Budget r.2 ⦄ := by
  apply WP.spec_mono (InteractionActivation.activates g id actions ho hholder hmenu hm hb hc hu hsource)
  intro r hr
  obtain ⟨hok, n, p, next, hp, hid, hnext, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  cases ha : g.actor <;> simpa [Budget, used, actorIndex, seat, ha, Array.set_val_eq] using budget

theorem cleanup_effect (g r : Game) (budget : Budget g) (he : InteractionCleanup.Effect g r) : Budget r := by
  unfold InteractionCleanup.Effect at he
  split at he
  · subst r; exact budget
  · obtain ⟨s0, s1, ready, turn, h0, h1, hr, ht, he⟩ := he
    subst r
    have b0 := congrArg List.length h0.board
    have b1 := congrArg List.length h1.board
    have br := congrArg List.length hr.board
    simp [Budget, used] at budget
    cases ha : g.active <;>
      simp [Budget, used, Foundation.other, actorIndex, Array.set_val_eq, ha,
        hr.graveyard, h0.graveyard, h1.graveyard, TwoDeck.atPlayer] at b0 b1 br ⊢ <;> omega

@[step] theorem cleanup (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g) (ht : g.turn.val < 65535) :
    Game.cleanup g ⦃ r => Budget r ⦄ := by
  have hb : ∀ p, (InteractionCleanup.seatAt g p).board.length ≤ 40 := by
    intro p
    have count := seat_total decks g h p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40
    omega
  apply WP.spec_mono (InteractionCleanup.cleanup g hb ht)
  intro r hr
  exact cleanup_effect g r budget hr

@[step] theorem targeted_cast (decks : Player → cards.Deck) (g : Game)
    (empty : g.triggers.pending.val = [])
    (h : Conserved decks g) (budget : Budget g) (hand : Usize) (payment next : interaction.ManaPool)
    (targets : Targets) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastTargeted hand payment targets ∈ actions.val)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (hpay : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r => r.1 = .Ok () ∧ Budget r.2 ⦄ := by
  obtain ⟨hh, hc, hs⟩ := cast_bounds decks g h hand hi
  have checked := InteractionCasting.targeted_cast g hand payment next targets actions ho holder hmenu hm hh hi hc hs hpay
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, remaining, stack, hremaining, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  cases ha : g.actor <;> simpa [Budget, used, actorIndex, seat, ha, Array.set_val_eq] using budget

@[step] theorem creature_cast (decks : Player → cards.Deck) (g : Game)
    (empty : g.triggers.pending.val = [])
    (h : Conserved decks g) (budget : Budget g) (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action) (ho : g.outcome = none)
    (holder : g.priority.holder = g.actor) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastPaid hand payment ∈ actions.val)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (hpay : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r => r.1 = .Ok () ∧ Budget r.2 ⦄ := by
  obtain ⟨hh, hc, hs⟩ := cast_bounds decks g h hand hi
  have checked := InteractionCasting.creature_cast g hand payment next actions ho holder hmenu hm hh hi hc hs hpay
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, remaining, stack, hremaining, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  cases ha : g.actor <;> simpa [Budget, used, actorIndex, seat, ha, Array.set_val_eq] using budget

@[step] theorem draw (g : Game) (budget : Budget g)
    (hh : (InteractionDraw.activeSeat g).hand.length ≤ 40) (hl : (InteractionDraw.activeSeat g).library.length ≤ 40) :
    Game.draw_for_turn g ⦃ r => Budget r ⦄ := by
  unfold Game.draw_for_turn
  rw [player_index_exact]
  simp only [bind_ok]
  have ha := actor_index_bound g.active
  step as ⟨s, back, hs, hback⟩
  have he : s = InteractionDraw.activeSeat g := by
    cases hp : g.active <;> simpa [InteractionDraw.activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp] using hs
  by_cases empty : s.library.val = []
  · have zero : s.library.length = 0 := by simpa using congrArg List.length empty
    simp only [pop_card, alloc.vec.Vec.is_empty, zero, Nat.reduceEqDiff, decide_true, ↓reduceIte, bind_ok]
    rw [Foundation.player_other_refines]
    simp only [bind_ok, hback]
    change WP.spec (Result.ok _) _
    rw [WP.spec_ok]
    cases hp : g.active <;> simpa [Budget, used, he, InteractionDraw.activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp, Array.set_val_eq] using budget

  · have pos : 0 < s.library.length := by simpa using List.length_pos_iff.mpr empty
    step with Opening.pop_spec s.library pos (by simpa only [he] using hl) as ⟨card, library, c, hc, hlib⟩
    rw [hc]
    have big : 40 < Usize.max := by
      rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
    have bound : s.hand.length < Usize.max := by rw [he]; omega
    step as ⟨hand, hhand⟩
    simp only [hback]
    cases hp : g.active <;> simpa [Budget, used, he, InteractionDraw.activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp, Array.set_val_eq] using budget

@[step] theorem discard (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (budget : Budget g) (i : Usize) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Discard i ∈ actions.val)
    (hi : i.val < (seat g).hand.length) (ht : g.turn.val < 65535) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ Budget r.2 ⦄ := by
  have total := seat_total decks g h g.actor
  rw [actor_seat] at total
  have hh : (seat g).hand.length ≤ 40 := by omega
  have hg : (seat g).graveyard.length ≤ 40 := by omega
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, hmenu, alloc.vec.Vec.deref]
  rw [contains_refines]
  simp only [Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok, player_index_exact]
  have ha := actor_index_bound g.actor
  step as ⟨s, back, hs, hback⟩
  have he : s = seat g := hs
  rw [he]
  step with CardMoves.remove_spec (seat g).hand i hi hh as ⟨c, hand, hc, hhand⟩
  rw [hback]
  step as ⟨s2, back2, hs2, hback2⟩
  have he2 : s2 = {seat g with hand := hand} := by
    simpa [Array.set_val_eq, List.getElem_set] using hs2
  rw [he2]
  step as ⟨grave, hgrave⟩
  simp only [hback2]
  have hset : (g.seats.set (actorIndex g.actor) {seat g with hand := hand}).set
      (actorIndex g.actor) {seat g with hand := hand, graveyard := grave} =
      (InteractionDiscard.discarded g hand grave).seats := by
    apply (Array.eq_iff _ _).mpr
    simp [InteractionDiscard.discarded, Array.set_val_eq, List.set_set]
  rw [hset]
  have conserved : Conserved decks (InteractionDiscard.discarded g hand grave) := by
    intro p
    exact (InteractionDiscard.transfer g i hi hand grave hhand (by simpa only [hc] using hgrave) p).trans (h p)
  have committed : Budget (InteractionDiscard.discarded g hand grave) := by
    have len : grave.length = (seat g).graveyard.length + 1 := by
      change grave.val.length = (seat g).graveyard.val.length + 1
      rw [hgrave]; simp
    simp [Budget, used] at budget
    cases ha : g.actor <;>
      simp [Budget, used, InteractionDiscard.discarded, actorIndex, seat, ha, Array.set_val_eq] at len ⊢ <;> omega
  have checked := cleanup decks (InteractionDiscard.discarded g hand grave) conserved committed ht
  simp only [InteractionDiscard.discarded, ho] at checked
  simp only [InteractionDiscard.discarded]
  step with checked as ⟨after,preserved⟩
  change (if after.outcome.isNone then (do
    let actor ← triggers.Batch.actor after.triggers
    match actor with
    | none => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),after)
    | some player => .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),{after with actor := player}))
    else .ok ((core.result.Result.Ok () : core.result.Result Unit errors.ActionError),after))
      ⦃ r => r.1 = .Ok () ∧ Budget r.2 ⦄
  by_cases live : after.outcome.isNone = true
  · simp only [live, ↓reduceIte]
    step with TriggerPlacement.actor_total after.triggers as ⟨actor,_⟩
    cases actor with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,preserved⟩
    | some player =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,preserved⟩
  · simp only [live, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨True.intro,preserved⟩


@[step] theorem first_pass (g : Game) (budget : Budget g) (actions : alloc.vec.Vec Action)
    (empty : g.triggers.pending.val = [])
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Budget r.2 ⦄ := by
  rw [InteractionPass.waiting g actions ho hmenu hm hh hp, WP.spec_ok]
  exact ⟨rfl, budget⟩

end InteractionObjectBudget
