import SpellDomain

open Aeneas Aeneas.Std mtg_engine
namespace SpellTemporaryBudget

/-- Each spent physical card can add at most four to an object's temporary
    statistics. Used cards never return to hand or library in this registry. -/
def Budget (g : Game) : Prop :=
  SpellTemporaryBounds.Bounded (4 * (InteractionObjectBudget.used g : Int)) g

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Budget g := by
  have b0 := (h.seats 0).board
  have b1 := (h.seats 1).board
  simp [OpeningRound.get] at b0 b1
  intro i
  fin_cases i <;> simp [b0,b1]

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Budget g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact opening (OpeningRound.get decks) g h

theorem used_bound (decks : Player → cards.Deck) (g : Game)
    (h : InteractionInventory.Conserved decks g) : InteractionObjectBudget.used g ≤ 80 := by
  have one := InteractionInventory.seat_total decks g h .One
  have two := InteractionInventory.seat_total decks g h .Two
  simp [TwoDeck.atPlayer,TwoDeck.player,InteractionObjectBudget.used] at one two ⊢
  omega

theorem bounded (decks : Player → cards.Deck) (g : Game)
    (h : InteractionInventory.Conserved decks g) (budget : Budget g) :
    SpellTemporaryBounds.Bounded 320 g := by
  have total := used_bound decks g h
  intro i p hp
  have t := budget i p hp
  simp only [SpellTemporaryBounds.Stats] at t ⊢
  omega

theorem monotone (g : Game) (lower upper : Int) (le : lower ≤ upper)
    (h : SpellTemporaryBounds.Bounded lower g) : SpellTemporaryBounds.Bounded upper g := by
  intro i p hp
  have t := h i p hp
  simp only [SpellTemporaryBounds.Stats] at t ⊢
  omega

theorem seats_eq (g r : Game) (h : Budget g) (eq : r.seats = g.seats) : Budget r := by
  unfold Budget SpellTemporaryBounds.Bounded InteractionObjectBudget.used at h ⊢
  simpa only [eq] using h

/-- Fresh permanents start with an empty temporary layer. Their allocation
    increases physical usage, so existing objects retain their budget. -/
theorem allocated (g : Game) (controller : Player) (after : Seat) (p : Permanent)
    (h : Budget g)
    (grave : after.graveyard = (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).graveyard)
    (board : after.board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).board.val ++ [p])
    (empty : p.temporary = spells.Temporary.NONE) :
    Budget {g with seats := g.seats.set (OpeningTransition.actorIndex controller) after} := by
  let r := {g with seats := g.seats.set (OpeningTransition.actorIndex controller) after}
  have growth : InteractionObjectBudget.used g ≤ InteractionObjectBudget.used r := by
    cases hc : controller <;>
      simp [r,InteractionObjectBudget.used,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,
        Array.set_val_eq,alloc.vec.Vec.length,grave,board,hc] <;> omega
  have old0 := h 0
  have old1 := h 1
  simp at old0 old1
  have fresh : SpellTemporaryBounds.Stats (4 * (InteractionObjectBudget.used g : Int)) p := by
    simp [SpellTemporaryBounds.Stats,empty,spells.Temporary.NONE]
  change SpellTemporaryBounds.Bounded (4 * (InteractionObjectBudget.used r : Int)) r
  apply monotone r (4 * (InteractionObjectBudget.used g : Int)) _ (by omega)
  intro i q hq
  fin_cases i <;> cases hc : controller
  all_goals
    simp [r,OpeningTransition.actorIndex,Array.set_val_eq,board,TwoDeck.atPlayer,TwoDeck.player,hc] at hq
  all_goals first
    | exact old0 q hq
    | exact old1 q hq
    | rcases hq with hq | rfl
      · first | exact old0 q hq | exact old1 q hq
      · exact fresh

set_option maxHeartbeats 800000 in
/-- Actual land play initializes temporary state and preserves the budget. -/
@[step] theorem land (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (allocation : InteractionObjectBudget.Budget g)
    (budget : Budget g) (i : Usize) (actions : alloc.vec.Vec Action) (live : g.outcome = none)
    (holder : g.priority.holder = g.actor) (menu : Game.legal_actions g = .ok actions)
    (member : Action.PlayLand i ∈ actions.val) (index : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Budget r.2 ⦄ := by
  have count := InteractionInventory.seat_total decks g inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  have cap := InteractionObjectBudget.capacity decks g inventory allocation
  apply WP.spec_mono (InteractionLand.plays g i actions live holder menu member (by omega) index (by omega) (by omega))
  rintro r ⟨ok,hand,board,next,hhand,hboard,hn,he⟩
  refine ⟨ok,?_⟩
  rw [he]
  have added := allocated g g.actor {InteractionActivation.seat g with hand,board}
    {id := g.next_id, card := (InteractionActivation.seat g).hand.val[i.val],
      tapped := false, sick := true, damage := 0#u16, plus_one_counters := 0#u16, token := none, temporary := spells.Temporary.NONE} budget
    (by simp only [InteractionInventory.actor_seat])
    (by simpa only [InteractionInventory.actor_seat] using hboard) rfl
  exact seats_eq _ _ added rfl

/-- The non-program creature branch also allocates a fresh empty layer. -/
@[step] theorem creature (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (allocation : InteractionObjectBudget.Budget g)
    (budget : Budget g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (damage : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p)
    (room : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [stack]; simp
  have hc := InteractionInventory.stack_supported decks g inventory spell mem
  have cap := InteractionObjectBudget.fresh_stack decks g inventory allocation spell mem
  have total := InteractionInventory.seat_total decks g inventory spell.controller
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
  apply WP.spec_mono (InteractionResolution.creature_resolves_expanded (InteractionStack.popped g rest) spell ordinary hc damage program
    (by simpa only [InteractionStack.popped] using
      (show (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max by omega))
    (by simpa only [InteractionStack.popped] using (show g.next_id.val < 255 by omega)) room)
  rintro r ⟨board,next,batch,hn,hboard,pending,active,he⟩
  rw [he]
  have added := allocated g spell.controller
    {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board}
    {id := g.next_id, card := spell.card, tapped := false, sick := true,
      damage := 0#u16, plus_one_counters := 0#u16, token := none, temporary := spells.Temporary.NONE} budget rfl
    (by simpa only [InteractionStack.popped] using hboard) rfl
  exact seats_eq _ _ added rfl

theorem zero (g : Game)
    (empty : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.temporary = spells.Temporary.NONE) : Budget g := by
  intro i p hp
  simp [SpellTemporaryBounds.Stats,empty i p hp,spells.Temporary.NONE]

theorem cleared (before after : Seat) (h : InteractionCleanup.Cleared before after) :
    ∀ p ∈ after.board.val, p.temporary = spells.Temporary.NONE := by
  intro p hp
  rw [h.board] at hp
  obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hp
  rfl

theorem readied (before after : Seat) (h : InteractionCleanup.Readied before after)
    (empty : ∀ p ∈ before.board.val, p.temporary = spells.Temporary.NONE) :
    ∀ p ∈ after.board.val, p.temporary = spells.Temporary.NONE := by
  intro p hp
  rw [h.board] at hp
  obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hp
  exact empty old hold

/-- End-of-turn expiration establishes zero temporary characteristics on both
    boards; untapping for the next turn preserves this reset. -/
theorem cleanup_effect (g r : Game) (budget : Budget g) (h : InteractionCleanup.Effect g r) : Budget r := by
  unfold InteractionCleanup.Effect at h
  split at h
  · rw [h]; exact budget
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := h
    have z0 := cleared _ _ h0
    have z1 := cleared _ _ h1
    have zr := readied _ _ hr (by split <;> assumption)
    apply zero
    intro i
    fin_cases i <;> cases ha : g.active
    all_goals
      simp [OpeningTransition.actorIndex,Foundation.other,Array.set_val_eq,ha]
    all_goals first | exact z0 | exact z1 | exact zr

@[step] theorem cleanup (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (budget : Budget g)
    (turn : g.turn.val < 65535) : Game.cleanup g ⦃ r => Budget r ⦄ := by
  have boards : ∀ p, (InteractionCleanup.seatAt g p).board.length ≤ 40 := by
    intro p
    have count := InteractionInventory.seat_total decks g inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40
    omega
  apply WP.spec_mono (InteractionCleanup.cleanup g boards turn)
  intro r hr
  exact cleanup_effect g r budget hr

/-- Resolution preserves the initialized temporary-stat budget: at most four
    is added, and exactly one physical spell enters the used-card count. -/
@[step] theorem program (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g)
    (allocation : InteractionObjectBudget.Budget g) (fresh : InteractionIdentity.Fresh g)
    (budget : Budget g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (program : spells.Program) (hab : (Mana.facts spell.card).ability = .Spell program)
    (legacy : spell.card.val < 52) (physical : SpellPhysical.Physical g)
    (counters : SpellCounterBound.Bounded 320 g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [stack]; simp
  have hc := InteractionInventory.stack_supported decks g inventory spell mem
  have shape := SpellRegistry.program_shape spell.card legacy program hab
  have domain := SpellDomain.popped_composition decks g inventory allocation fresh rest spell stack
    (bounded decks g inventory budget) counters cards combat blockers program legacy hab
  have nonalloc := SpellNoAllocation.ordinary spell.card legacy program hab
  have inv := SpellResolutionInventory.preserves decks g inventory rest spell ordinary stack program hab nonalloc physical domain
  rw [SpellProgram.dispatch _ spell program ordinary legacy hab] at inv ⊢
  apply WP.spec_mono (WP.spec_and inv
    (SpellPost.resolve _ spell program ordinary domain.targets domain.head domain.next domain.post))
  rintro r ⟨conserved,after,failed,pruned,he,hp,hr⟩
  have afterbound := SpellDomain.temporary (4 * (InteractionObjectBudget.used g : Int))
    (InteractionStack.popped g rest) after spell program _ _ failed shape.1 shape.2 he budget
  have prunedbound := SpellTemporaryBounds.post _ after pruned spell hp afterbound
  have resultbound := SpellTemporaryBounds.finish _ pruned spell.controller failed prunedbound
  have frame := SpellAllocation.resolution (InteractionStack.popped g rest) after pruned r spell program _ _ failed he nonalloc hp hr
  have used := SpellAllocation.used_resolution decks g r inventory conserved rest spell stack frame
  unfold Budget
  rw [used]
  rw [hr] at ⊢
  simpa only [Nat.cast_add,Nat.cast_one,Int.mul_add,Int.mul_one] using resultbound

#print axioms cleanup
#print axioms creature
#print axioms land
#print axioms initialized
#print axioms program
end SpellTemporaryBudget
