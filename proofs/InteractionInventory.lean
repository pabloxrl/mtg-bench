import LegacyRegistry
import InteractionInvariant

open Aeneas Aeneas.Std mtg_engine

namespace InteractionInventory
open OpeningActions OpeningTransition

def seatCards (s : Seat) : List cards.Card :=
  s.hand.val ++ s.library.val ++ s.graveyard.val ++ s.board.val.map Permanent.card

def stackCards (stack : List StackSpell) (p : Player) : List cards.Card :=
  (stack.filter (fun spell => decide (spell.controller = p))).map StackSpell.card

def inventory (g : Game) (p : Player) : List cards.Card :=
  seatCards (TwoDeck.atPlayer g.seats (TwoDeck.player p)) ++ stackCards g.stack.val p

def Conserved (decks : Player → cards.Deck) (g : Game) : Prop :=
  ∀ p, (inventory g p).Perm (Foundation.deckList (decks p))

theorem stack_partition (stack : List StackSpell) :
    (stackCards stack .One).length + (stackCards stack .Two).length = stack.length := by
  induction stack with
  | nil => simp [stackCards]
  | cons spell rest ih =>
    cases hp : spell.controller <;> simp [stackCards, hp] at * <;> omega

theorem seat_total (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g) (p : Player) :
    (TwoDeck.atPlayer g.seats (TwoDeck.player p)).hand.length +
    (TwoDeck.atPlayer g.seats (TwoDeck.player p)).library.length +
    (TwoDeck.atPlayer g.seats (TwoDeck.player p)).graveyard.length +
    (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length +
    (stackCards g.stack.val p).length = 40 := by
  have count := (h p).length_eq
  simpa [inventory, seatCards, OpeningInvariant.deck_length, Nat.add_assoc] using count

theorem stack_bound (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g) :
    g.stack.length ≤ 80 := by
  have one := seat_total decks g h .One
  have two := seat_total decks g h .Two
  have partition := stack_partition g.stack.val
  change g.stack.val.length ≤ 80
  omega

theorem deck_supported (d : cards.Deck) : ∀ c ∈ Foundation.deckList d, c.val < 60 := by
  cases d <;> decide +kernel

theorem supported (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g)
    (p : Player) (c : cards.Card) (hc : c ∈ inventory g p) : c.val < 60 :=
  deck_supported (decks p) c ((h p).mem_iff.mp hc)

theorem supported_legacy (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g)
    (legacy : LegacyRegistry.Decks decks) (p : Player) (c : cards.Card) (hc : c ∈ inventory g p) : c.val < 52 :=
  LegacyRegistry.card_bound (decks p) (legacy p) c ((h p).mem_iff.mp hc)

/-- Stack objects participate in the per-player forty-card inventory. -/
@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Conserved (fun p => OpeningRound.get decks (actorFin p)) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h p
  have hs := h.seats (actorFin p)
  have seat_eq : TwoDeck.atPlayer g.seats (TwoDeck.player p) = OpeningRound.get g.seats (actorFin p) := by
    cases p <;> rfl
  unfold inventory
  rw [seat_eq]
  simp only [seatCards, hs.graveyard, hs.board, h.stack, stackCards,
    List.filter_nil, List.map_nil, List.append_nil]
  exact hs.cards

theorem move_to_tail (hand tail : List cards.Card) (i : Nat) (hi : i < hand.length) :
    (hand.eraseIdx i ++ tail ++ [hand[i]]).Perm (hand ++ tail) := by
  have removed := (List.getElem_cons_eraseIdx_perm hi).append_right tail
  apply List.Perm.trans _ removed
  simpa [List.append_assoc] using
    (List.perm_append_comm : ((hand.eraseIdx i ++ tail) ++ [hand[i]]).Perm
      ([hand[i]] ++ (hand.eraseIdx i ++ tail)))

/-- The state committed by a cast transfers one physical card to its
    controller's stack inventory without changing either player's multiset. -/
theorem cast_inventory (g : Game) (hand : Usize) (targets : Targets)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (remaining : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell)
    (hremaining : remaining.val = (InteractionActivation.seat g).hand.val.eraseIdx hand.val)
    (hstack : stack.val = g.stack.val ++ [{ability := none, card := (InteractionActivation.seat g).hand.val[hand.val]'hi, controller := g.actor, targets := targets}])
    (next : interaction.ManaPool) (p : Player) :
    (inventory {g with seats := g.seats.set (actorIndex g.actor) {InteractionActivation.seat g with hand := remaining}, mana := g.mana.set (actorIndex g.actor) next, stack := stack, priority := {g.priority with passed := false}} p).Perm
      (inventory g p) := by
  have moved := move_to_tail (InteractionActivation.seat g).hand.val
    ((InteractionActivation.seat g).library.val ++ (InteractionActivation.seat g).graveyard.val ++
      (InteractionActivation.seat g).board.val.map Permanent.card ++ stackCards g.stack.val g.actor) hand.val hi
  cases ha : g.actor <;> cases hp : p
  all_goals
    simp [inventory, seatCards, stackCards, hstack, hremaining, ha, hp,
      actorIndex, InteractionActivation.seat, TwoDeck.atPlayer, TwoDeck.player,
      Array.set_val_eq, List.append_assoc] at moved ⊢
  all_goals exact moved

theorem actor_seat (g : Game) :
    TwoDeck.atPlayer g.seats (TwoDeck.player g.actor) = InteractionActivation.seat g := by
  cases ha : g.actor <;> simp [TwoDeck.atPlayer, TwoDeck.player, InteractionActivation.seat, actorIndex, ha]

theorem cast_bounds (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g)
    (hand : Usize) (hi : hand.val < (InteractionActivation.seat g).hand.length) :
    (InteractionActivation.seat g).hand.length ≤ 40 ∧
      ((InteractionActivation.seat g).hand.val[hand.val]'hi).val < 60 ∧ g.stack.length ≤ 80 := by
  have total := seat_total decks g h g.actor
  rw [actor_seat] at total
  refine ⟨by omega, ?_, stack_bound decks g h⟩
  apply supported decks g h g.actor
  simp only [inventory, seatCards, actor_seat]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (List.getElem_mem hi))))

@[step] theorem targeted_cast_preserves (decks : Player → cards.Deck) (g : Game)
    (empty : g.triggers.pending.val = [])
    (h : Conserved decks g) (hand : Usize) (payment next : interaction.ManaPool)
    (targets : Targets) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastTargeted hand payment targets ∈ actions.val)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (hpay : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r => r.1 = .Ok () ∧ Conserved decks r.2 ⦄ := by
  obtain ⟨hh, hc, hs⟩ := cast_bounds decks g h hand hi
  have checked := InteractionCasting.targeted_cast g hand payment next targets actions ho holder hmenu hm hh hi hc hs hpay
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, remaining, stack, hremaining, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  intro p
  exact (cast_inventory g hand targets hi remaining stack hremaining hstack next p).trans (h p)

@[step] theorem creature_cast_preserves (decks : Player → cards.Deck) (g : Game)
    (empty : g.triggers.pending.val = [])
    (h : Conserved decks g) (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action) (ho : g.outcome = none)
    (holder : g.priority.holder = g.actor) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastPaid hand payment ∈ actions.val)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (hpay : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r => r.1 = .Ok () ∧ Conserved decks r.2 ⦄ := by
  obtain ⟨hh, hc, hs⟩ := cast_bounds decks g h hand hi
  have checked := InteractionCasting.creature_cast g hand payment next actions ho holder hmenu hm hh hi hc hs hpay
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, remaining, stack, hremaining, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  intro p
  exact (cast_inventory g hand .None hi remaining stack hremaining hstack next p).trans (h p)

theorem stack_card_mem (g : Game) (spell : StackSpell) (hs : spell ∈ g.stack.val) :
    spell.card ∈ stackCards g.stack.val spell.controller := by
  apply List.mem_map.mpr
  refine ⟨spell, ?_, rfl⟩
  simp [List.mem_filter, hs]

theorem stack_supported (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g)
    (spell : StackSpell) (hs : spell ∈ g.stack.val) : spell.card.val < 60 := by
  apply supported decks g h spell.controller
  exact List.mem_append_right _ (stack_card_mem g spell hs)

/-- A spell still on the stack reserves one of its controller's forty cards,
    so moving it into that graveyard cannot overflow the forty-card bound. -/
theorem controller_grave_room (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (spell : StackSpell) (hs : spell ∈ g.stack.val) :
    (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.length < 40 := by
  have total := seat_total decks g h spell.controller
  have mem := stack_card_mem g spell hs
  have positive : 0 < (stackCards g.stack.val spell.controller).length := List.length_pos_of_mem mem
  omega

@[step] theorem first_pass_preserves (decks : Player → cards.Deck) (g : Game)
    (empty : g.triggers.pending.val = [])
    (h : Conserved decks g) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Conserved decks r.2 ⦄ := by
  rw [InteractionPass.waiting g actions ho hmenu hm hh hp, WP.spec_ok]
  exact ⟨rfl, h⟩

end InteractionInventory
