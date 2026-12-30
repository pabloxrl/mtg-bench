import InteractionIdentity
import SpellLandSelection
import SpellResourceAllocation

open Aeneas Aeneas.Std mtg_engine
namespace InteractionSupportedBoards
open OpeningTransition OpeningActions InteractionInventory InteractionActivation

def Supported (g : Game) : Prop :=
  ∀ player, ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val, p.card.val < 52

theorem board_bounds (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g) :
    ∀ player, (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.length ≤ 40 := by
  intro player
  have count := seat_total decks g h player
  omega

theorem hand_bound (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g) :
    (seat g).hand.length ≤ 40 := by
  have count := seat_total decks g h g.actor
  rw [actor_seat] at count
  omega

theorem hand_supported (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g) (legacy : LegacyRegistry.Decks decks) :
    ∀ c ∈ (seat g).hand.val, c.val < 52 := by
  intro c hc
  apply supported_legacy decks g h legacy g.actor
  simp [inventory, seatCards, actor_seat, hc]

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Supported g := by
  have b0 := (h.seats 0).board
  have b1 := (h.seats 1).board
  simp [OpeningRound.get] at b0 b1
  intro player
  cases player <;> simp [TwoDeck.atPlayer, TwoDeck.player, b0, b1]

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Supported g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact opening (OpeningRound.get decks) g h

/-- The non-damage resolver cannot allocate one of the internal spell-only
    definitions. Its registry boundary follows from the actual catalog. -/
@[step] theorem creature (decks : Player → cards.Deck) (g : Game)
    (h : Supported g) (conserved : Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (legacy : LegacyRegistry.Decks decks) (physical : SpellPhysical.Physical g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hs : g.stack.val = rest.val ++ [spell])
    (hv : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (hp : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Supported r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [hs]; simp
  have hc : spell.card.val < 52 := by
    apply supported_legacy decks g conserved legacy spell.controller
    exact List.mem_append_right _ (stack_card_mem g spell mem)
  have card := hc
  have cap := InteractionObjectBudget.fresh_stack decks g conserved budget spell mem
  have count := board_bounds decks g conserved spell.controller
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  apply WP.spec_mono (InteractionResolution.creature_resolves (InteractionStack.popped g rest) spell ordinary hc hv hp
    (by simpa [InteractionStack.popped] using (show (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max by omega))
    (by simpa [InteractionStack.popped] using (show g.next_id.val < 255 by omega)))
  intro r hr
  obtain ⟨board, next, hn, hboard, he⟩ := hr
  rw [he]
  have added : ∀ p ∈ board.val, p.card.val < 52 := by
    rw [hboard]
    intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with old | rfl
    · exact h spell.controller p old
    · exact card
  intro player
  cases hc : spell.controller <;> cases player
  all_goals simp [InteractionStack.popped, actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, hc]
  · exact added
  · exact h .Two
  · exact h .One
  · exact added

/-- Actual menu membership supplies hand bounds, card type and priority holder
    for land play; no fresh card-support premise is injected at application. -/
@[step] theorem land (decks : Player → cards.Deck) (g : Game)
    (h : Supported g) (conserved : Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (fresh : InteractionIdentity.Fresh g)
    (legacy : LegacyRegistry.Decks decks)
    (live : g.outcome = none) (phase : g.phase = .Main1 ∨ g.phase = .Main2)
    (point : g.priority_point = none) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (i : Usize) (hm : Action.PlayLand i ∈ actions.val) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Supported r.2 ⦄ := by
  have bounds := board_bounds decks g conserved
  have hh := hand_bound decks g conserved
  obtain ⟨timing, unused, c, selected, card⟩ := SpellLandSelection.from_inventory decks g conserved fresh legacy
    live phase point actions menu i hm
  have hi := (List.getElem?_eq_some_iff.mp selected).1
  have selectedCard := (List.getElem?_eq_some_iff.mp selected).2
  have holder : g.priority.holder = g.actor := by
    cases ha : g.actor <;> cases hp : g.priority.holder <;>
      simp [InteractionGameCastMenu.sorcery, InteractionPriority.same, ha, hp] at timing ⊢
  have cap := InteractionObjectBudget.fresh_hand decks g conserved budget i hi
  have ab : (seat g).board.length ≤ 40 := by simpa only [actor_seat] using bounds g.actor
  apply WP.spec_mono (InteractionLand.plays g i actions live holder menu hm hh hi ab (by omega))
  intro r hr
  obtain ⟨hok, hand, board, next, hhand, hboard, hn, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  have added : ∀ p ∈ board.val, p.card.val < 52 := by
    rw [hboard]
    intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with old | rfl
    · exact h g.actor p (by simpa only [actor_seat] using old)
    · simpa only [selectedCard] using card
  intro player
  cases ha : g.actor <;> cases player
  all_goals simp [actorIndex, seat, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, ha]
  · exact added
  · exact h .Two
  · exact h .One
  · exact added

/-- The zero-reserve damage domain is derived from initialized structural
    invariants. Positive effect reserves still require the damage-budget proof. -/
theorem ready (decks : Player → cards.Deck) (g : Game)
    (h : Supported g) (conserved : Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (fresh : InteractionIdentity.Fresh g) (temporary : SpellTemporaryBounds.Bounded 320 g)
    (counters : SpellCounterBound.Bounded 320 g) :
    InteractionEffects.Ready g 0 := by
  have per_player : ∀ player, InteractionEffects.BoardReady (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board 0 := by
    intro player
    refine ⟨board_bounds decks g conserved player, h player,
      InteractionIdentity.board_bound decks g fresh conserved budget player,
      InteractionIdentity.board_unique g fresh player, ?_, ?_⟩
    · intro p hp
      have base := SpellRegistry.base_toughness p.card (h player p hp)
      have temp : SpellTemporaryBounds.Stats 320 p := by
        cases player
        · exact temporary 0 p hp
        · exact temporary 1 p hp
      simp only [SpellTemporaryBounds.Stats] at temp
      have printed : (PermanentToughness.printed p).val ≤ 7 := by
        cases token : p.token <;> simp [PermanentToughness.printed,token] <;> exact base
      have counter : p.plus_one_counters.val ≤ 320 := by
        cases player
        · exact counters 0 p hp
        · exact counters 1 p hp
      refine ⟨by omega,by omega,by omega,?_⟩
      simp only [PermanentToughness.effective]
      omega
    · intro p hp
      scalar_tac
  intro i
  fin_cases i
  · exact per_player .One
  · exact per_player .Two

theorem supported_keys (g : Game) : Supported g ↔
    ∀ key ∈ InteractionDamageInventory.objectKeys g, key.2 < 52 := by
  constructor
  · intro h key mem
    simp only [InteractionDamageInventory.objectKeys, List.mem_append, List.mem_map] at mem
    rcases mem with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact h .One p hp
    · exact h .Two p hp
  · intro h player p hp
    apply h (p.id.val, p.card.val)
    cases player <;> simp only [InteractionDamageInventory.objectKeys, List.mem_append, List.mem_map]
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

@[step] theorem damage (decks : Player → cards.Deck) (g : Game)
    (h : Supported g) (conserved : Conserved decks g)
    (legacy : LegacyRegistry.Decks decks) (physical : SpellPhysical.Physical g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hs : g.stack.val = rest.val ++ [spell]) (a b : U16)
    (hab : (Mana.facts spell.card).ability = .Damage a b)
    (hd : InteractionEffects.Ready g (a.val + b.val))
    (hcs : g.combat.length ≤ 40) (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Supported r ⦄ := by
  apply WP.spec_mono (InteractionDamageInventory.preserves_full decks g conserved physical rest spell ordinary hs a b hab hd hcs hblocks)
  intro r hr
  apply (supported_keys r).mpr
  intro key mem
  exact (supported_keys g).mp h key (hr.2.2.2.2.subset mem)

@[step] theorem resolver (decks : Player → cards.Deck) (g : Game)
    (h : Supported g) (conserved : Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (legacy : LegacyRegistry.Decks decks) (physical : SpellPhysical.Physical g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hs : g.stack.val = rest.val ++ [spell])
    (hd : ∀ a b, (Mana.facts spell.card).ability = .Damage a b → InteractionEffects.Ready g (a.val + b.val))
    (hcs : g.combat.length ≤ 40) (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (programs : ∀ program, (Mana.facts spell.card).ability = .Spell program →
      SpellPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Supported r ⦄ := by
  classical
  by_cases damaging : ∃ a b, (Mana.facts spell.card).ability = .Damage a b
  · obtain ⟨a, b, hab⟩ := damaging
    exact damage decks g h conserved legacy physical rest spell ordinary hs a b hab (hd a b hab) hcs hblocks
  · by_cases typed : ∃ program, (Mana.facts spell.card).ability = .Spell program
    · obtain ⟨program,hab⟩ := typed
      have registered : spell.card.val < 52 := by
        apply supported_legacy decks g conserved legacy spell.controller
        apply List.mem_append_right
        apply stack_card_mem
        rw [hs]; simp
      apply WP.spec_mono (SpellResolutionInventory.preserves decks g conserved rest spell ordinary hs program hab
        (SpellNoAllocation.ordinary spell.card registered program hab) physical (programs program hab))
      intro r inv player p hp
      apply InteractionInventory.supported_legacy decks r inv legacy player
      simp only [InteractionInventory.inventory,InteractionInventory.seatCards,List.mem_append,List.mem_map]
      exact Or.inl (Or.inr ⟨p,hp,rfl⟩)
    · apply creature decks g h conserved budget legacy physical rest spell ordinary hs
      · intro a b hab
        exact damaging ⟨a,b,hab⟩
      · intro program hab
        exact typed ⟨program,hab⟩

end InteractionSupportedBoards
