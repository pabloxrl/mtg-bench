import ActivatedCombatMembership

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatCapacity
open ActivatedCombatMembership AdvancedSurvivors
attribute [local instance] Classical.propDecidable

noncomputable def creatureIds (ps : List Permanent) : List Nat :=
  (ps.filter (fun p => !(decide (TwoDeck.land p.card.val)))).map (fun p => p.id.val)

theorem creature_count (ps : List Permanent) :
    (creatureIds ps).length = (ps.map (fun p => SpellResource.nonland p.card)).sum := by
  induction ps with
  | nil => simp [creatureIds]
  | cons p ps ih =>
    by_cases land : TwoDeck.land p.card.val
    · simpa [creatureIds,land,SpellResource.nonland,
        show p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37 from land] using ih
    · simp [creatureIds,land,SpellResource.nonland,show ¬(p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37) from land] at ih ⊢
      omega

theorem nonlands (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (player : Player) :
    (creatureIds (board g player).val).length ≤ 24 := by
  have eq := ((inventory player).map SpellResource.nonland).sum_eq
  have bound := SpellResource.deck_nonlands (decks player)
  rw [← eq] at bound
  simp [ActivatedInventory.inventory,InteractionInventory.seatCards,List.map_map,Function.comp_def] at bound
  rw [creature_count]
  unfold board
  omega

theorem referenced (g : Game) (player : Player) (id : Nat)
    (ref : Reference g player id) : id ∈ creatureIds (board g player).val := by
  obtain ⟨p,hp,rfl,nonland⟩ := ref
  apply List.mem_map.mpr
  exact ⟨p,List.mem_filter.mpr ⟨hp,by simp [nonland]⟩,rfl⟩

theorem attackers (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (combat : Valid g) : g.combat.length ≤ 24 := by
  have subset : ((g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker).Subset
      (creatureIds (board g g.active).val) := by
    intro id member
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
    exact referenced g g.active c.attacker (combat.attackerRefs c hc)
  have length := combat.attackers.length_le_of_subset subset
  have cap := nonlands decks g inventory g.active
  simp only [List.length_map] at length
  change g.combat.val.length ≤ 24
  omega

theorem blockers (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (combat : Valid g) :
    ((g.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers).length ≤ 24 := by
  have subset : ((g.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers).Subset
      (creatureIds (board g (Foundation.other g.active)).val) := by
    intro id member
    obtain ⟨c,hc,hid⟩ := List.mem_flatMap.mp member
    exact referenced g (Foundation.other g.active) id (combat.blockerRefs c hc id hid)
  exact le_trans (combat.blockers.length_le_of_subset subset)
    (nonlands decks g inventory (Foundation.other g.active))

#print axioms creature_count
#print axioms nonlands
#print axioms attackers
#print axioms blockers
end ActivatedCombatCapacity
