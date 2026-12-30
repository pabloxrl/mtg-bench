import ActivatedInvariant
import SpellMenuMembership

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedMenuMembership
open InteractionActivation SpellMenuMembership

theorem casts (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (legacy : LegacyRegistry.Decks decks) (action : Action) :
    action ∈ InteractionGameOrder.casts g ↔
      InteractionHandCastMenu.HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
        (InteractionTargetPool.targets g) (seat g).hand.length action := by
  have count := ActivatedInventory.seat_total decks g inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  simp [alloc.vec.Vec.length] at count
  apply hand _ _ _ _ (by omega) _ _ action
  · intro c hc
    apply ActivatedInventory.supported_legacy decks g inventory legacy g.actor
    simp [ActivatedInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat,hc]
  · apply InteractionTargetPool.targets_bound
    intro i
    fin_cases i
    · have h := ActivatedInventory.seat_total decks g inventory .One
      simp [TwoDeck.atPlayer,TwoDeck.player] at h
      simp
      omega
    · have h := ActivatedInventory.seat_total decks g inventory .Two
      simp [TwoDeck.atPlayer,TwoDeck.player] at h
      simp
      omega

theorem member (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (legacy : LegacyRegistry.Decks decks) (action : Action)
    (h : action ∈ SpellLegalMenu.menu g) : Member g action := by
  unfold SpellLegalMenu.menu at h
  split at h
  · simp only [SpellGameMenu.priority,List.mem_append,List.mem_filter] at h
    rcases h with (⟨mana | spell,_⟩ | activated) | control
    · exact Or.inl (Or.inr (Or.inr (Or.inl (by simpa only [InteractionInventory.actor_seat] using mana))))
    · exact Or.inl (Or.inr (Or.inl ((casts decks g inventory legacy action).mp spell)))
    · exact Or.inr activated
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      exact Or.inl (Or.inr (Or.inr (Or.inr control)))
  · simp only [SpellMainMenu.menu,List.mem_append,List.mem_filter] at h
    rcases h with ((⟨lands | spell,_⟩ | activated) | mana) | control
    · apply Or.inl; apply Or.inl
      split at lands
      · exact ⟨by assumption,lands⟩
      · simp at lands
    · exact Or.inl (Or.inr (Or.inl ((casts decks g inventory legacy action).mp spell)))
    · exact Or.inr activated
    · exact Or.inl (Or.inr (Or.inr (Or.inl mana)))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      exact Or.inl (Or.inr (Or.inr (Or.inr control)))

#print axioms casts
#print axioms member
end ActivatedMenuMembership
