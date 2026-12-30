import InteractionDamageBudget
import SpellObjects

open Aeneas Aeneas.Std mtg_engine
namespace InteractionIdentity
open OpeningTransition OpeningActions InteractionInventory InteractionActivation

def ids (g : Game) : List Nat :=
  g.seats[0].board.val.map (fun p => p.id.val) ++ g.seats[1].board.val.map (fun p => p.id.val)

structure Fresh (g : Game) : Prop where
  below : ∀ id ∈ ids g, id < g.next_id.val
  unique : (ids g).Nodup

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Fresh g := by
  have b0 := (h.seats 0).board
  have b1 := (h.seats 1).board
  simp [OpeningRound.get] at b0 b1
  have empty : ids g = [] := by simp [ids, b0, b1]
  constructor <;> simp [empty]

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Fresh g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact opening (OpeningRound.get decks) g h

theorem allocated (g r : Game) (h : Fresh g)
    (hi : (ids r).Perm (ids g ++ [g.next_id.val]))
    (hn : r.next_id.val = g.next_id.val + 1) : Fresh r := by
  constructor
  · intro id mem
    have := hi.mem_iff.mp mem
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with mem | rfl
    · have := h.below id mem; omega
    · omega
  · apply hi.nodup_iff.mpr
    simp only [List.nodup_append, List.nodup_singleton, and_true]
    refine ⟨h.unique, trivial, ?_⟩
    intro id mem other hm
    simp only [List.mem_singleton] at hm
    subst other
    have := h.below id mem
    omega

theorem board_unique (g : Game) (h : Fresh g) (player : Player)
    (p : Permanent) (hp : p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val)
    (q : Permanent) (hq : q ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val)
    (he : p.id = q.id) : p = q := by
  have nodup := (List.nodup_append.mp h.unique)
  have here : ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map (fun p => p.id.val)).Nodup := by
    cases player
    · exact nodup.1
    · exact nodup.2.1
  exact List.inj_on_of_nodup_map here hp hq (congrArg UScalar.val he)

theorem board_bound (decks : Player → cards.Deck) (g : Game)
    (h : Fresh g) (conserved : Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (player : Player) (p : Permanent)
    (hp : p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val) : p.id.val < 80 := by
  have capacity := InteractionObjectBudget.capacity decks g conserved budget
  have mem : p.id.val ∈ ids g := by
    cases player <;> simp [ids, TwoDeck.atPlayer, TwoDeck.player] at hp ⊢
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  have bound := h.below p.id.val mem
  omega

/-- Allocation appends the fresh identifier to one controller's board, so the
    global two-board identifier list gains precisely that identifier. -/
theorem appended (g : Game) (controller : Player) (board : alloc.vec.Vec Permanent)
    (card : cards.Card) (next : U8)
    (hb : board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).board.val ++
      [{id := g.next_id, card := card, tapped := false, sick := true, damage := 0#u16, plus_one_counters := 0#u16, token := none, temporary := spells.Temporary.NONE}]) :
    (ids {g with seats := g.seats.set (actorIndex controller) {TwoDeck.atPlayer g.seats (TwoDeck.player controller) with board := board}, next_id := next}).Perm (ids g ++ [g.next_id.val]) := by
  have moved := (List.perm_append_comm : ([g.next_id.val] ++ g.seats[1].board.val.map (fun p => p.id.val)).Perm
      (g.seats[1].board.val.map (fun p => p.id.val) ++ [g.next_id.val])).append_left
        (g.seats[0].board.val.map (fun p => p.id.val))
  cases hp : controller <;>
    simp [ids, hb, hp, actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.append_assoc] at moved ⊢
  exact moved

@[step] theorem creature (decks : Player → cards.Deck) (g : Game)
    (h : Fresh g) (conserved : Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hs : g.stack.val = rest.val ++ [spell])
    (hv : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (hprogram : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program)
    (room : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Fresh r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [hs]; simp
  have cap := InteractionObjectBudget.fresh_stack decks g conserved budget spell mem
  have hc := stack_supported decks g conserved spell mem
  have total := seat_total decks g conserved spell.controller
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  have hb : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max := by omega
  apply WP.spec_mono (InteractionResolution.creature_resolves_expanded (InteractionStack.popped g rest) spell ordinary hc hv hprogram hb (by simpa [InteractionStack.popped] using (show g.next_id.val < 255 by omega)) room)
  intro r hr
  obtain ⟨board, next, batch, hn, hboard, pending, active, he⟩ := hr
  rw [he]
  apply allocated (InteractionStack.popped g rest) _ ⟨h.below, h.unique⟩
  · exact appended (InteractionStack.popped g rest) spell.controller board spell.card next hboard
  · exact hn

@[step] theorem land (decks : Player → cards.Deck) (g : Game)
    (h : Fresh g) (conserved : Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (i : Usize) (actions : alloc.vec.Vec Action) (ho : g.outcome = none)
    (holder : g.priority.holder = g.actor) (menu : Game.legal_actions g = .ok actions)
    (hm : Action.PlayLand i ∈ actions.val) (hi : i.val < (seat g).hand.length) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Fresh r.2 ⦄ := by
  have count := seat_total decks g conserved g.actor
  rw [actor_seat] at count
  have hh : (seat g).hand.length ≤ 40 := by omega
  have hb : (seat g).board.length ≤ 40 := by omega
  have cap := InteractionObjectBudget.fresh_hand decks g conserved budget i hi
  apply WP.spec_mono (InteractionLand.plays g i actions ho holder menu hm hh hi hb (by omega))
  intro r hr
  obtain ⟨hok, hand, board, next, hhand, hboard, hn, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  apply allocated g _ h _ hn
  have perm := appended g g.actor board ((seat g).hand.val[i.val]'hi) next
    (by simpa only [actor_seat] using hboard)
  cases ha : g.actor <;> simpa [ids, seat, actorIndex, ha, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq] using perm

theorem retained (g r : Game) (h : Fresh g) (hn : r.next_id = g.next_id)
    (hs : (ids r).Sublist (ids g)) : Fresh r := by
  refine ⟨?_, h.unique.sublist hs⟩
  intro id mem
  rw [hn]
  exact h.below id (hs.subset mem)

@[step] theorem damage (decks : Player → cards.Deck) (g : Game)
    (h : Fresh g) (conserved : Conserved decks g) (physical : SpellPhysical.Physical g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hs : g.stack.val = rest.val ++ [spell]) (a b : U16)
    (hab : (Mana.facts spell.card).ability = .Damage a b)
    (hd : InteractionEffects.Ready g (a.val + b.val))
    (hcs : g.combat.length ≤ 40) (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Fresh r ⦄ := by
  apply WP.spec_mono (InteractionDamageInventory.preserves_full decks g conserved physical rest spell ordinary hs a b hab hd hcs hblocks)
  intro r hr
  apply retained g r h hr.2.1
  have sub := hr.2.2.2.2.map Prod.fst
  simpa [ids, InteractionDamageInventory.objectKeys, InteractionStack.popped,
    List.map_append, List.map_map, Function.comp_def] using sub

@[step] theorem program (decks : Player → cards.Deck) (g : Game)
    (h : Fresh g) (conserved : Conserved decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hs : g.stack.val = rest.val ++ [spell]) (program : spells.Program)
    (hab : (Mana.facts spell.card).ability = .Spell program)
    (nonalloc : SpellNoAllocation.Program program)
    (domain : SpellPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Fresh r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [hs]; simp
  have hc := stack_supported decks g conserved spell mem
  rw [SpellProgram.dispatch_expanded _ spell program ordinary hc hab]
  apply WP.spec_mono (SpellPost.resolve _ spell program ordinary domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,he,hp,hr⟩
  have frame := SpellAllocation.resolution (InteractionStack.popped g rest) after pruned r spell program _ _ failed he nonalloc hp hr
  apply retained g r h frame.2.1
  have sub := (SpellObjects.resolution (InteractionStack.popped g rest) after pruned r spell program _ _ failed he nonalloc hp hr).map Prod.fst
  simpa [ids,SpellObjects.keys,SpellObjects.key,InteractionStack.popped,
    List.map_append,List.map_map,Function.comp_def] using sub

@[step] theorem resolver (decks : Player → cards.Deck) (g : Game)
    (h : Fresh g) (conserved : Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (physical : SpellPhysical.Physical g) (room : g.triggers.pending.length < Usize.max)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hs : g.stack.val = rest.val ++ [spell])
    (hd : ∀ a b, (Mana.facts spell.card).ability = .Damage a b → InteractionEffects.Ready g (a.val + b.val))
    (hcs : g.combat.length ≤ 40) (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (nonalloc : ∀ program, (Mana.facts spell.card).ability = .Spell program → SpellNoAllocation.Program program)
    (programs : ∀ program, (Mana.facts spell.card).ability = .Spell program →
      SpellPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Fresh r ⦄ := by
  classical
  by_cases damaging : ∃ a b, (Mana.facts spell.card).ability = .Damage a b
  · obtain ⟨a, b, hab⟩ := damaging
    exact damage decks g h conserved physical rest spell ordinary hs a b hab (hd a b hab) hcs hblocks
  · by_cases typed : ∃ program, (Mana.facts spell.card).ability = .Spell program
    · obtain ⟨prog,hab⟩ := typed
      exact program decks g h conserved rest spell ordinary hs prog hab (nonalloc prog hab) (programs prog hab)
    · apply creature decks g h conserved budget rest spell ordinary hs _ _ room
      · intro a b hab
        exact damaging ⟨a,b,hab⟩
      · intro prog hab
        exact typed ⟨prog,hab⟩

@[step] theorem resolving_pass (decks : Player → cards.Deck) (g : Game)
    (h : Fresh g) (conserved : Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (physical : SpellPhysical.Physical g) (room : g.triggers.pending.length < Usize.max)
    (actions : alloc.vec.Vec Action) (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : 0 < g.stack.length)
    (ordinary : ∀ spell ∈ g.stack.val, spell.ability = none)
    (hd : ∀ spell ∈ g.stack.val, ∀ a b, (Mana.facts spell.card).ability = .Damage a b →
      InteractionEffects.Ready g (a.val + b.val))
    (hcs : g.combat.length ≤ 40) (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (nonalloc : ∀ spell ∈ g.stack.val, ∀ program, (Mana.facts spell.card).ability = .Spell program → SpellNoAllocation.Program program)
    (programs : ∀ rest spell, rest.val ++ [spell] = g.stack.val → ∀ program,
      (Mana.facts spell.card).ability = .Spell program →
        SpellPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Fresh r.2 ⦄ := by
  have resolve : ∀ rest spell, rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Fresh r ⦄ := by
    intro rest spell he
    have mem : spell ∈ g.stack.val := by rw [← he]; simp
    exact resolver decks g h conserved budget physical room rest spell (ordinary spell mem) he.symm (hd spell mem) hcs hblocks (nonalloc spell mem) (programs rest spell he)
  exact InteractionPass.resolves_actor_stable g actions Fresh ho hmenu hm hh hp hs resolve
    (fun r player valid => ⟨valid.below,valid.unique⟩)

@[step] theorem targeted_cast (decks : Player → cards.Deck) (g : Game)
    (empty : g.triggers.pending.val = [])
    (h : Conserved decks g) (fresh : Fresh g) (hand : Usize) (payment next : interaction.ManaPool)
    (targets : Targets) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastTargeted hand payment targets ∈ actions.val)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (hpay : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r => r.1 = .Ok () ∧ Fresh r.2 ⦄ := by
  obtain ⟨hh, hc, hs⟩ := cast_bounds decks g h hand hi
  have checked := InteractionCasting.targeted_cast g hand payment next targets actions ho holder hmenu hm hh hi hc hs hpay
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, remaining, stack, hremaining, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  apply retained g _ fresh
  · rfl
  ·
    have equal : ids {g with seats := g.seats.set (actorIndex g.actor) {seat g with hand := remaining}, mana := g.mana.set (actorIndex g.actor) next, stack := stack, priority := {g.priority with passed := false}} = ids g := by
      cases ha : g.actor <;> simp [ids, actorIndex, seat, ha, Array.set_val_eq]
    rw [equal]

@[step] theorem creature_cast (decks : Player → cards.Deck) (g : Game)
    (empty : g.triggers.pending.val = [])
    (h : Conserved decks g) (fresh : Fresh g) (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action) (ho : g.outcome = none)
    (holder : g.priority.holder = g.actor) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastPaid hand payment ∈ actions.val)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (hpay : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r => r.1 = .Ok () ∧ Fresh r.2 ⦄ := by
  obtain ⟨hh, hc, hs⟩ := cast_bounds decks g h hand hi
  have checked := InteractionCasting.creature_cast g hand payment next actions ho holder hmenu hm hh hi hc hs hpay
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, remaining, stack, hremaining, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  apply retained g _ fresh
  · rfl
  ·
    have equal : ids {g with seats := g.seats.set (actorIndex g.actor) {seat g with hand := remaining}, mana := g.mana.set (actorIndex g.actor) next, stack := stack, priority := {g.priority with passed := false}} = ids g := by
      cases ha : g.actor <;> simp [ids, actorIndex, seat, ha, Array.set_val_eq]
    rw [equal]

theorem tapping_ids (board : alloc.vec.Vec Permanent) (n : Usize) (p : Permanent)
    (hp : board.val[n.val]? = some p) :
    (board.set n {p with tapped := true}).val.map (fun p => p.id.val) = board.val.map (fun p => p.id.val) := by
  have hn := (List.getElem?_eq_some_iff.mp hp).1
  have he := (List.getElem?_eq_some_iff.mp hp).2
  simp only [alloc.vec.Vec.set_val_eq, List.map_set]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_set]
    split
    · rename_i eq
      subst j
      simpa only [List.getElem_map] using congrArg (fun p => p.id.val) he.symm
    · rfl

@[step] theorem mana (g : Game) (fresh : Fresh g) (id : U8) (actions : alloc.vec.Vec Action)
    (empty : g.triggers.pending.val = [])
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (hm : Action.ActivateMana id ∈ actions.val)
    (hb : (seat g).board.length ≤ 40) (hc : ∀ p ∈ (seat g).board.val, p.card.val < 34)
    (source : Action.ActivateMana id ∈ InteractionManaMenu.menu (pool g) (seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ Fresh r.2 ⦄ := by
  have unique : ∀ p ∈ (seat g).board.val, ∀ q ∈ (seat g).board.val, p.id = q.id → p = q := by
    rw [← actor_seat]
    exact board_unique g fresh g.actor
  apply WP.spec_mono (InteractionActivation.activates g id actions ho holder menu hm hb hc unique source)
  intro r hr
  obtain ⟨hok, n, p, next, hp, hid, hnext, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  apply retained g _ fresh
  · rfl
  ·
    have same := tapping_ids (seat g).board n p hp
    cases ha : g.actor <;> simp [ids, actorIndex, seat, ha, Array.set_val_eq] at same ⊢ <;> rw [same]

theorem cleanup_effect (g r : Game) (fresh : Fresh g) (he : InteractionCleanup.Effect g r) : Fresh r := by
  unfold InteractionCleanup.Effect at he
  split at he
  · subst r; exact fresh
  · obtain ⟨s0, s1, ready, turn, h0, h1, hr, ht, he⟩ := he
    subst r
    apply retained g _ fresh
    · rfl
    ·
      have same0 : s0.board.val.map (fun p => p.id.val) = g.seats[0].board.val.map (fun p => p.id.val) := by
        simp [h0.board, List.map_map, Function.comp_def, TurnSeats.cleared, TwoDeck.atPlayer]
      have same1 : s1.board.val.map (fun p => p.id.val) = g.seats[1].board.val.map (fun p => p.id.val) := by
        simp [h1.board, List.map_map, Function.comp_def, TurnSeats.cleared, TwoDeck.atPlayer]
      have samer : ready.board.val.map (fun p => p.id.val) = (if g.active = .One then s1 else s0).board.val.map (fun p => p.id.val) := by
        simp [hr.board, List.map_map, Function.comp_def, TurnSeats.ready]
      cases ha : g.active <;>
        simp [ids, Foundation.other, actorIndex, Array.set_val_eq, ha] at samer ⊢ <;> rw [samer] <;> simp [same0, same1]

@[step] theorem cleanup (decks : Player → cards.Deck) (g : Game)
    (conserved : Conserved decks g) (fresh : Fresh g) (ht : g.turn.val < 65535) :
    Game.cleanup g ⦃ r => Fresh r ⦄ := by
  have hb : ∀ p, (InteractionCleanup.seatAt g p).board.length ≤ 40 := by
    intro p
    have count := seat_total decks g conserved p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40
    omega
  apply WP.spec_mono (InteractionCleanup.cleanup g hb ht)
  intro r hr
  exact cleanup_effect g r fresh hr

@[step] theorem draw (g : Game) (fresh : Fresh g)
    (hh : (InteractionDraw.activeSeat g).hand.length ≤ 40) (hl : (InteractionDraw.activeSeat g).library.length ≤ 40) :
    Game.draw_for_turn g ⦃ r => Fresh r ⦄ := by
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
    constructor
    · cases hp : g.active <;> simpa [ids, he, InteractionDraw.activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp, Array.set_val_eq] using fresh.below
    · cases hp : g.active <;> simpa [ids, he, InteractionDraw.activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp, Array.set_val_eq] using fresh.unique

  · have pos : 0 < s.library.length := by simpa using List.length_pos_iff.mpr empty
    step with Opening.pop_spec s.library pos (by simpa only [he] using hl) as ⟨card, library, c, hc, hlib⟩
    rw [hc]
    have big : 40 < Usize.max := by
      rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
    have bound : s.hand.length < Usize.max := by rw [he]; omega
    step as ⟨hand, hhand⟩
    simp only [hback]
    constructor
    · cases hp : g.active <;> simpa [ids, he, InteractionDraw.activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp, Array.set_val_eq] using fresh.below
    · cases hp : g.active <;> simpa [ids, he, InteractionDraw.activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp, Array.set_val_eq] using fresh.unique

@[step] theorem discard (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (fresh : Fresh g) (i : Usize) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Discard i ∈ actions.val)
    (hi : i.val < (seat g).hand.length) (ht : g.turn.val < 65535) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ Fresh r.2 ⦄ := by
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
  have committed : Fresh (InteractionDiscard.discarded g hand grave) := by
    constructor
    · cases ha : g.actor <;> simpa [ids, InteractionDiscard.discarded, actorIndex, seat, ha, Array.set_val_eq] using fresh.below
    · cases ha : g.actor <;> simpa [ids, InteractionDiscard.discarded, actorIndex, seat, ha, Array.set_val_eq] using fresh.unique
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
      ⦃ r => r.1 = .Ok () ∧ Fresh r.2 ⦄
  by_cases live : after.outcome.isNone = true
  · simp only [live, ↓reduceIte]
    step with TriggerPlacement.actor_total after.triggers as ⟨actor,_⟩
    cases actor with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,⟨preserved.below,preserved.unique⟩⟩
    | some player =>
      simp only [WP.spec_ok]
      exact ⟨True.intro,⟨preserved.below,preserved.unique⟩⟩
  · simp only [live, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨True.intro,⟨preserved.below,preserved.unique⟩⟩


end InteractionIdentity
