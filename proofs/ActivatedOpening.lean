import ActivatedGameDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedOpening
open OpeningTransition

theorem inventory (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g)
    (legacy : LegacyRegistry.Decks (fun p => decks (actorFin p))) :
    ActivatedInventory.Conserved (fun p => decks (actorFin p)) g := by
  intro player
  have hs := h.seats (actorFin player)
  have seat_eq : TwoDeck.atPlayer g.seats (TwoDeck.player player) =
      OpeningRound.get g.seats (actorFin player) := by cases player <;> rfl
  unfold ActivatedInventory.inventory
  rw [seat_eq]
  simp only [InteractionInventory.seatCards,hs.graveyard,hs.board,h.stack,
    ActivatedInventory.stackCards,List.filter_nil,List.map_nil,List.append_nil]
  exact hs.cards

/-- London mulligans and bottoming preserve the same forty-card domain used
    by activated priority transitions, including the empty-stack budget. -/
theorem domain (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g)
    (legacy : LegacyRegistry.Decks (fun p => decks (actorFin p))) :
    ActivatedGameDomain.Domain (fun p => decks (actorFin p)) g := by
  have cards := inventory decks g h legacy
  have board : ∀ i : Fin 2, g.seats.val[i.val].board.val = [] := by
    intro i
    exact (h.seats i).board
  have mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0 := by
    intro i
    have one := h.mana .one
    have two := h.mana .two
    change g.mana.val[0].amounts.val = List.replicate 6 0#u16 at one
    change g.mana.val[1].amounts.val = List.replicate 6 0#u16 at two
    fin_cases i
    · simp [InteractionMana.amounts,one]
    · simp [InteractionMana.amounts,two]
  refine ⟨⟨⟨cards,InteractionIdentity.opening decks g h,InteractionObjectBudget.opening decks g h,?_,
      InteractionInvariant.opening decks g h,h.triggers_empty,legacy⟩,?_,ActivatedPotential.reset _ g cards h.stack mana,
      SpellResource.opening decks g h,?_⟩,?_,?_⟩
  · intro spell member
    rw [h.stack] at member
    contradiction
  · intro i p hp
    rw [board i] at hp
    contradiction
  · constructor <;> intro i p hp <;> simp [board i] at hp
  · simp [alloc.vec.Vec.length,h.combat]
  · intro c hc
    simp [h.combat] at hc

@[step] theorem declaration (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g)
    (legacy : LegacyRegistry.Decks (fun p => decks (actorFin p))) (phase : g.phase = .Mulligan) (m : Bool)
    (legal : m = true → (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ OpeningInvariant.Inv decks r.2 ∧
        ActivatedGameDomain.Domain (fun p => decks (actorFin p)) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.declaration_preserves h phase m legal)
  exact fun r result => ⟨result.1,result.2.1,domain decks r.2 result.2.1 legacy⟩

@[step] theorem bottom (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g)
    (legacy : LegacyRegistry.Decks (fun p => decks (actorFin p))) (phase : g.phase = .Bottom) (index : Usize)
    (legal : index.val < (OpeningRound.get g.seats (actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r =>
      r.1 = .Ok () ∧ OpeningInvariant.Inv decks r.2 ∧
        ActivatedGameDomain.Domain (fun p => decks (actorFin p)) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.bottom_preserves h phase index legal)
  exact fun r result => ⟨result.1,result.2.1,domain decks r.2 result.2.1 legacy⟩

#print axioms domain
#print axioms declaration
#print axioms bottom
end ActivatedOpening
