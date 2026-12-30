import SpellResourceResolution

open Aeneas Aeneas.Std mtg_engine
namespace SpellResourceAllocation
open SpellResource

theorem seats_eq (g r : Game) (h : Budget g) (hs : r.seats = g.seats) : Budget r := by
  rcases h with ⟨positive,hp,ht⟩
  constructor
  · simpa only [SpellResource.objects,hs] using positive
  · simpa only [SpellResource.power,SpellResource.objects,graveCredit,hs] using hp
  · simpa only [SpellResource.toughness,SpellResource.objects,graveCredit,hs] using ht

/-- Tapping and declaration changes preserve the exact temporary statistics. -/
theorem statistics_eq (g r : Game) (h : Budget g)
    (stats : (objects r).map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) =
      (objects g).map (fun p => (p.temporary.power.val,p.temporary.toughness.val)))
    (grave : graveCredit r = graveCredit g) : Budget r := by
  have hp := congrArg (fun xs : List (Int × Int) => (xs.map Prod.fst).sum) stats
  have ht := congrArg (fun xs : List (Int × Int) => (xs.map Prod.snd).sum) stats
  simp only [List.map_map,Function.comp_def] at hp ht
  refine ⟨?_,?_,?_⟩
  · intro p member
    have mem : (p.temporary.power.val,p.temporary.toughness.val) ∈
        (objects g).map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) := by
      rw [← stats]
      exact List.mem_map.mpr ⟨p,member,rfl⟩
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    have ep := congrArg Prod.fst eq
    have et := congrArg Prod.snd eq
    have positive := h.nonnegative q hq
    dsimp only at ep et
    omega
  · simpa only [power,hp,grave] using h.power
  · simpa only [toughness,ht,grave] using h.toughness

theorem allocated (g : Game) (controller : Player) (after : Seat) (p : Permanent)
    (h : Budget g)
    (grave : after.graveyard = (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).graveyard)
    (board : after.board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).board.val ++ [p])
    (empty : p.temporary = spells.Temporary.NONE) :
    Budget {g with seats := g.seats.set (OpeningTransition.actorIndex controller) after} := by
  have old0 : ∀ q ∈ g.seats.val[0].board.val, 0 ≤ q.temporary.power.val ∧ 0 ≤ q.temporary.toughness.val :=
    fun q hq => h.nonnegative q (List.mem_append.mpr (Or.inl hq))
  have old1 : ∀ q ∈ g.seats.val[1].board.val, 0 ≤ q.temporary.power.val ∧ 0 ≤ q.temporary.toughness.val :=
    fun q hq => h.nonnegative q (List.mem_append.mpr (Or.inr hq))
  have fresh : 0 ≤ p.temporary.power.val ∧ 0 ≤ p.temporary.toughness.val := by
    simp [empty,spells.Temporary.NONE]
  constructor
  · intro q hq
    cases hc : controller
    all_goals
      simp [objects,OpeningTransition.actorIndex,Array.set_val_eq,board,TwoDeck.atPlayer,TwoDeck.player,hc] at hq
    · rcases hq with hq | rfl | hq
      · exact old0 q hq
      · exact fresh
      · exact old1 q hq
    · rcases hq with hq | hq | rfl
      · exact old0 q hq
      · exact old1 q hq
      · exact fresh
  · have hp := h.power
    cases hc : controller <;>
      simpa [power,objects,graveCredit,OpeningTransition.actorIndex,Array.set_val_eq,
        board,grave,TwoDeck.atPlayer,TwoDeck.player,hc,empty,spells.Temporary.NONE] using hp
  · have ht := h.toughness
    cases hc : controller <;>
      simpa [toughness,objects,graveCredit,OpeningTransition.actorIndex,Array.set_val_eq,
        board,grave,TwoDeck.atPlayer,TwoDeck.player,hc,empty,spells.Temporary.NONE] using ht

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
  have all : ∀ p ∈ objects g, p.temporary = spells.Temporary.NONE := by
    intro p hp
    simp only [objects,List.mem_append] at hp
    rcases hp with hp | hp
    · exact empty 0 p hp
    · exact empty 1 p hp
  have pow : (objects g).map (fun p => p.temporary.power.val) = (objects g).map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro p hp
    simp [all p hp,spells.Temporary.NONE]
  have tough : (objects g).map (fun p => p.temporary.toughness.val) = (objects g).map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro p hp
    simp [all p hp,spells.Temporary.NONE]
  constructor
  · intro p hp; simp [all p hp,spells.Temporary.NONE]
  · simp [power,pow]
  · simp [toughness,tough]

/-- End-of-turn expiration establishes zero temporary characteristics on both
    boards; untapping for the next turn preserves this reset. -/
theorem cleanup_effect (g r : Game) (budget : Budget g) (h : InteractionCleanup.Effect g r) : Budget r := by
  unfold InteractionCleanup.Effect at h
  split at h
  · rw [h]; exact budget
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := h
    have z0 := SpellTemporaryBudget.cleared _ _ h0
    have z1 := SpellTemporaryBudget.cleared _ _ h1
    have zr := SpellTemporaryBudget.readied _ _ hr (by split <;> assumption)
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


#print axioms cleanup

#print axioms land
#print axioms creature
end SpellResourceAllocation
