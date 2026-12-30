import SharedCombatProjection
import SharedDefinedCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedMarkedCore

set_option maxHeartbeats 600000 in
/-- Damage marking changes no physical inventory, allocation credit, counter
credit or captured source payload. The resource core is independent of life. -/
theorem preserves (decks : Player → cards.Deck) (g : Game) (s0 s1 : Seat)
    (damage : Array U16 240#usize) (before : SharedDefinedCore.Core decks g)
    (zero : AdvancedResolve.Marked {g.seats[0] with life := s0.life} s0 damage)
    (one : AdvancedResolve.Marked {g.seats[1] with life := s1.life} s1 damage) :
    SharedDefinedCore.Core decks {g with seats := (g.seats.set 0#usize s0).set 1#usize s1} := by
  let after := {g with seats := (g.seats.set 0#usize s0).set 1#usize s1}
  change SharedDefinedCore.Core decks after
  have inventory : SharedInventory.Conserved decks after := by
    intro player
    apply List.Perm.trans _ (before.inventory player)
    apply SharedInventory.seats_conserve g after rfl
    intro player
    cases player <;>
      simp [after,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
        SharedCombatProjection.inventory zero,SharedCombatProjection.inventory one]
    all_goals exact List.Perm.refl _
  have ids : InteractionIdentity.ids after = InteractionIdentity.ids g := by
    simp [after,InteractionIdentity.ids,Array.set_val_eq,
      SharedCombatProjection.identities zero,SharedCombatProjection.identities one]
  have tokens : TokenCapacity.remaining after = TokenCapacity.remaining g := by
    simp [after,TokenCapacity.remaining,Array.set_val_eq,
      SharedCombatProjection.token_credit zero,SharedCombatProjection.token_credit one]
    rfl
  have counters : CounterCapacity.remaining after = CounterCapacity.remaining g := by
    simp [after,CounterCapacity.remaining,Array.set_val_eq,
      SharedCombatProjection.counter_credit zero,SharedCombatProjection.counter_credit one]
    rfl
  have used : CounterCapacity.used after = CounterCapacity.used g := by
    simp [after,CounterCapacity.used,Array.set_val_eq,
      SharedCombatProjection.counters zero,SharedCombatProjection.counters one]
  have events : EventCapacity.remaining after = EventCapacity.remaining g := by
    simp [after,EventCapacity.remaining,Array.set_val_eq,
      SharedCombatProjection.event_credit zero,SharedCombatProjection.event_credit one]
    rfl
  have resources : SharedPostResources.Bundle after := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa only [ids,show after.next_id = g.next_id from rfl] using before.resources.1.below
    · simpa only [ids] using before.resources.1.unique
    · simpa only [TokenCapacity.Budget,tokens,show after.next_id = g.next_id from rfl] using before.resources.2.1
    · simpa only [CounterCapacity.Budget,used,counters] using before.resources.2.2
  have recipe : SharedRecipeResources.Budget after := by
    simpa only [SharedRecipeResources.Budget,tokens,counters,used,
      show after.next_id = g.next_id from rfl] using before.recipe
  have board : SharedBoardRegistry.Registered after := by
    have registered {initial next : Seat} (effect : AdvancedResolve.Marked initial next damage)
        (prior : ∀ p ∈ initial.board.val, p.card.val < 60) :
        ∀ p ∈ next.board.val, p.card.val < 60 := by
      intro p hp
      have mapped := SharedCombatProjection.mapped_actual effect (fun q => q.card.val) (by intros; rfl)
      have member : p.card.val ∈ initial.board.val.map (fun q => q.card.val) := by
        rw [← mapped]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨q,hq,same⟩ := List.mem_map.mp member
      rw [← same]; exact prior q hq
    intro i
    fin_cases i <;> simp [after,Array.set_val_eq]
    · exact registered zero (before.board 0)
    · exact registered one (before.board 1)
  have stats : (SpellResource.objects after).map SharedTemporaryFrames.stats =
      (SpellResource.objects g).map SharedTemporaryFrames.stats := by
    simp [SpellResource.objects,after,Array.set_val_eq,List.map_append,
      SharedCombatProjection.temporary zero,SharedCombatProjection.temporary one]
  have grave : SpellResource.graveCredit after = SpellResource.graveCredit g := by
    simp [SpellResource.graveCredit,after,Array.set_val_eq,zero.graveyard,one.graveyard]
  have growth := SharedTemporaryFrames.zeros g after 0 before.temporary.nonnegative
    (by simpa using List.Perm.of_eq stats) (by rw [grave])
  have temporary : SpellResource.Budget after := by
    refine ⟨growth.nonnegative,?_,?_⟩
    · have old := before.temporary.power
      have changed := growth.power
      rw [grave]
      omega
    · have old := before.temporary.toughness
      have changed := growth.toughness
      rw [grave]
      omega
  have eventBudget : EventCapacity.Budget after := by
    unfold EventCapacity.Budget
    rw [events]
    exact before.events
  exact ⟨⟨⟨inventory,resources,eventBudget,board⟩,recipe,temporary⟩,before.pending,before.payloads⟩

#print axioms preserves
end SharedMarkedCore
