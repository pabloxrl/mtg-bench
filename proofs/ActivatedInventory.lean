import ActivatedExecution
import InteractionInventory

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedInventory

/-- Only spell cards, never ability snapshots, occupy physical stack inventory. -/
def stackCards (stack : List StackSpell) (player : Player) : List cards.Card :=
  (stack.filter (fun entry => entry.ability.isNone && decide (entry.controller = player))).map StackSpell.card

def inventory (g : Game) (player : Player) : List cards.Card :=
  InteractionInventory.seatCards (TwoDeck.atPlayer g.seats (TwoDeck.player player)) ++
    stackCards g.stack.val player

/-- Announcing an ability introduces no physical card, even when the source's
    identity also appears in a battlefield or graveyard. -/
theorem append_ability (stack : List StackSpell) (entry : StackSpell)
    (source : U8) (program : spells.Program)
    (payload : entry.ability = some (source, program)) (player : Player) :
    stackCards (stack ++ [entry]) player = stackCards stack player := by
  simp [stackCards, payload]

/-- Paying a tap cost retains every physical card on the source's battlefield. -/
theorem paid_board (board : alloc.vec.Vec Permanent) (index : Usize)
    (source : Permanent) (tapped : Bool) (selected : board.val[index.val]? = some source) :
    (board.set index {source with tapped}).val.map Permanent.card = board.val.map Permanent.card := by
  have hn := (List.getElem?_eq_some_iff.mp selected).1
  have he := (List.getElem?_eq_some_iff.mp selected).2
  simp only [alloc.vec.Vec.set_val_eq, List.map_set]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_set]
    split
    · rename_i eq
      subst j
      simpa only [List.getElem_map] using congrArg Permanent.card he.symm
    · rfl

theorem paid_identities (board : alloc.vec.Vec Permanent) (index : Usize)
    (source : Permanent) (tapped : Bool) (selected : board.val[index.val]? = some source) :
    (board.set index {source with tapped}).val.map Permanent.id = board.val.map Permanent.id := by
  have hn := (List.getElem?_eq_some_iff.mp selected).1
  have he := (List.getElem?_eq_some_iff.mp selected).2
  simp only [alloc.vec.Vec.set_val_eq, List.map_set]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_set]
    split
    · rename_i eq
      subst j
      simpa only [List.getElem_map] using congrArg Permanent.id he.symm
    · rfl

/-- The state committed by the extracted activation transition preserves physical
    inventory. Cost payment and adding a source snapshot cannot create a card. -/
theorem committed (g : Game) (source : Permanent) (index : Usize)
    (targets : Targets) (effect : activated.Effect) (paid : activated.Paid)
    (stack : alloc.vec.Vec StackSpell)
    (selected : (InteractionActivation.seat g).board.val[index.val]? = some source)
    (result : ActivatedExecution.StackResult g source targets effect stack) (player : Player) :
    inventory {g with
      seats := g.seats.set (OpeningTransition.actorIndex g.actor)
        {InteractionActivation.seat g with board :=
          (InteractionActivation.seat g).board.set index {source with tapped := paid.tapped}}
      mana := g.mana.set (OpeningTransition.actorIndex g.actor) paid.pool
      stack := stack, priority := {g.priority with passed := false}} player = inventory g player := by
  have cards := paid_board (InteractionActivation.seat g).board index source paid.tapped selected
  have stackEq : stackCards stack.val player = stackCards g.stack.val player := by
    cases effect with
    | Mana kind amount => rw [result]
    | Program program =>
      change stack.val = _ at result
      rw [result]
      exact append_ability _ _ source.id program rfl player
  cases ha : g.actor <;> cases player <;>
    simp [inventory, InteractionInventory.seatCards, OpeningTransition.actorIndex,
      InteractionActivation.seat, TwoDeck.atPlayer, TwoDeck.player,
      Array.set_val_eq, ha] at cards stackEq ⊢ <;> simp only [cards, stackEq]

/-- Tapping a source cannot create, destroy or rename a battlefield object. -/
theorem committed_identities (g : Game) (source : Permanent) (index : Usize)
    (paid : activated.Paid) (stack : alloc.vec.Vec StackSpell)
    (selected : (InteractionActivation.seat g).board.val[index.val]? = some source)
    (player : Player) :
    let next := {g with
      seats := g.seats.set (OpeningTransition.actorIndex g.actor)
        {InteractionActivation.seat g with board :=
          (InteractionActivation.seat g).board.set index {source with tapped := paid.tapped}}
      mana := g.mana.set (OpeningTransition.actorIndex g.actor) paid.pool
      stack := stack, priority := {g.priority with passed := false}}
    (TwoDeck.atPlayer next.seats (TwoDeck.player player)).board.val.map Permanent.id =
      (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map Permanent.id := by
  have identities := paid_identities (InteractionActivation.seat g).board index source paid.tapped selected
  cases ha : g.actor <;> cases player <;>
    simp [OpeningTransition.actorIndex, InteractionActivation.seat, TwoDeck.atPlayer,
      TwoDeck.player, Array.set_val_eq, ha] at identities ⊢ <;> exact identities

open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

@[step] theorem preserves (g : Game) (p : Permanent) (payment : interaction.ManaPool)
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
      r.1 = .Ok () ∧ ∀ player, inventory r.2 player = inventory g player ⦄ := by
  apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp capacity)
  intro r hr
  obtain ⟨ok, index, stack, selected, result, state⟩ := hr
  refine ⟨ok, ?_⟩
  intro player
  rw [state]
  exact committed g p index targets ability.effect paid stack selected result player

@[step] theorem preserves_identities (g : Game) (p : Permanent) (payment : interaction.ManaPool)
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
      r.1 = .Ok () ∧ r.2.next_id = g.next_id ∧ ∀ player,
        (TwoDeck.atPlayer r.2.seats (TwoDeck.player player)).board.val.map Permanent.id =
          (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map Permanent.id ⦄ := by
  apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp capacity)
  intro r hr
  obtain ⟨ok, index, stack, selected, result, state⟩ := hr
  refine ⟨ok, by rw [state], ?_⟩
  intro player
  rw [state]
  exact committed_identities g p index paid stack selected player

/-- The physical-card invariant is initialized by the actual forty-card game
    constructor, including the activated fixture. -/
def Conserved (decks : Player → cards.Deck) (g : Game) : Prop :=
  ∀ player, (inventory g player).Perm (Foundation.deckList (decks player))

theorem seat_total (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g) (p : Player) :
    (TwoDeck.atPlayer g.seats (TwoDeck.player p)).hand.length +
    (TwoDeck.atPlayer g.seats (TwoDeck.player p)).library.length +
    (TwoDeck.atPlayer g.seats (TwoDeck.player p)).graveyard.length +
    (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length +
    (stackCards g.stack.val p).length = 40 := by
  have count := (h p).length_eq
  simpa [inventory, InteractionInventory.seatCards, OpeningInvariant.deck_length, Nat.add_assoc] using count

theorem supported (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g)
    (p : Player) (c : cards.Card) (hc : c ∈ inventory g p) : c.val < 60 :=
  InteractionInventory.deck_supported (decks p) c ((h p).mem_iff.mp hc)

theorem supported_legacy (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g)
    (legacy : LegacyRegistry.Decks decks) (p : Player) (c : cards.Card) (hc : c ∈ inventory g p) : c.val < 52 :=
  LegacyRegistry.card_bound (decks p) (legacy p) c ((h p).mem_iff.mp hc)

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Conserved (fun p => OpeningRound.get decks (actorFin p)) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h player
  have hs := h.seats (actorFin player)
  have seat_eq : TwoDeck.atPlayer g.seats (TwoDeck.player player) =
      OpeningRound.get g.seats (actorFin player) := by cases player <;> rfl
  unfold inventory
  rw [seat_eq]
  simp only [InteractionInventory.seatCards, hs.graveyard, hs.board, h.stack,
    stackCards, List.filter_nil, List.map_nil, List.append_nil]
  exact hs.cards

#print axioms preserves_identities
#print axioms committed_identities
#print axioms initialized
#print axioms committed
#print axioms preserves
#print axioms append_ability
#print axioms paid_board
end ActivatedInventory

