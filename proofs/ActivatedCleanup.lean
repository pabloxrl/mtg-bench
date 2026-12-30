import ActivatedSimpleWindows

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCleanup
open OpeningTransition ActivatedInventory InteractionCleanup
open InteractionInventory (seatCards)

theorem effect_preserves (g r : Game) (he : Effect g r) (p : Player) : inventory r p = inventory g p := by
  unfold Effect at he
  split at he
  · subst r; rfl
  · obtain ⟨s0, s1, ready, turn, h0, h1, hr, ht, he⟩ := he
    subst r
    have c0 := h0.cards
    have c1 := h1.cards
    have cr := hr.cards
    cases ha : g.active <;> cases p
    all_goals simp [inventory, seatAt, TwoDeck.atPlayer, TwoDeck.player, Foundation.other,
      actorIndex, Array.set_val_eq, ha] at cr c0 c1 ⊢
    all_goals first | exact c0 | exact c1 | rw [cr, c0] | rw [cr, c1]

theorem frames (g r : Game) (effect : Effect g r) :
    r.stack = g.stack ∧ r.mana = g.mana ∧ r.combat = g.combat := by
  unfold Effect at effect
  split at effect
  · subst r; exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    exact ⟨rfl,rfl,rfl⟩

theorem cleared_bounds (s r : Seat) (h : Cleared s r) :
    ∀ p ∈ r.board.val, ActivatedBoardFrames.Bounds p := by
  intro p hp
  rw [h.board] at hp
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp hp
  simp [TurnSeats.cleared,ActivatedBoardFrames.Bounds,SpellTemporaryBounds.Stats,spells.Temporary.NONE]

theorem readied_bounds (s r : Seat) (h : Readied s r)
    (bounds : ∀ p ∈ s.board.val, ActivatedBoardFrames.Bounds p) :
    ∀ p ∈ r.board.val, ActivatedBoardFrames.Bounds p := by
  intro p hp
  rw [h.board] at hp
  obtain ⟨old,present,rfl⟩ := List.mem_map.mp hp
  exact bounds old present

theorem bounds (g r : Game) (bounded : ActivatedBoardFrames.Bounded g) (effect : Effect g r) :
    ActivatedBoardFrames.Bounded r := by
  unfold Effect at effect
  split at effect
  · subst r; exact bounded
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    have zero := cleared_bounds _ _ h0
    have one := cleared_bounds _ _ h1
    have new := readied_bounds _ _ hr (by split <;> assumption)
    intro i
    fin_cases i <;> cases active : g.active <;>
      simp [Foundation.other,actorIndex,Array.set_val_eq,active]
    all_goals first | exact zero | exact one | exact new

theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedGameDomain.Domain decks g) (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (effect : Effect g r) : ActivatedGameDomain.Domain decks r := by
  have triggers : r.triggers = g.triggers := by
    unfold Effect at effect
    split at effect
    · rw [effect]
    · obtain ⟨s0,s1,ready,turn,_,_,_,_,rfl⟩ := effect
      rfl
  have frame := frames g r effect
  have inventory : Conserved decks r := by
    intro player
    rw [effect_preserves g r effect player]
    exact domain.core.structural.inventory player
  refine ⟨⟨⟨inventory,InteractionIdentity.cleanup_effect g r domain.core.structural.identities effect,
    InteractionObjectBudget.cleanup_effect g r domain.core.structural.allocation effect,?_,
    InteractionCleanup.effect_protocol g r domain.core.structural.protocol effect,
    by rw [triggers]; exact domain.core.structural.triggers_empty,domain.core.structural.legacy⟩,
    bounds g r domain.core.bounds effect,?_,
    SpellResourceAllocation.cleanup_effect g r domain.core.resource effect,
    DeploymentPlain.cleanup domain.core.plain effect⟩,?_,?_⟩
  · rw [frame.1]; exact domain.core.structural.payload
  · apply ActivatedPotential.reset decks r inventory (by rw [frame.1]; exact empty)
    intro i
    rw [frame.2.1]
    exact mana i
  · rw [frame.2.2]; exact domain.geometry.combat
  · intro c hc
    rw [frame.2.2] at hc
    exact domain.geometry.blockers c hc

@[step] theorem cleanup (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (turn : g.turn.val < 65535) :
    Game.cleanup g ⦃ r => ActivatedGameDomain.Domain decks r ⦄ := by
  have boards : ∀ p, (seatAt g p).board.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total decks g domain.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40
    omega
  apply WP.spec_mono (InteractionCleanup.cleanup g boards turn)
  exact fun r effect => preserves decks g r domain empty mana effect

#print axioms effect_preserves
#print axioms bounds
#print axioms preserves
#print axioms cleanup
end ActivatedCleanup
