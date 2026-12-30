import ActivatedCasting
import ActivatedMenuMembership
import InteractionCastSelection

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCastLegal
open DeploymentAPI

@[step] theorem paid (decks : Player → cards.Deck) (g : Game) (h : ActivatedInvariant.Domain decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (i : Usize) (payment : interaction.ManaPool)
    (member : Action.CastPaid i payment ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.CastPaid i payment) ⦃ r => r.1 = .Ok () ∧
      ActivatedInvariant.Domain decks r.2 ∧ CastEffect g i payment .None r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g h.structural.inventory h.structural.identities h.structural.legacy h.structural.triggers_empty live priority)
  have offered : (.CastPaid i payment) ∈ actions.val := by simpa only [order] using member
  have members := ActivatedMenuMembership.member decks g h.structural.inventory h.structural.legacy (.CastPaid i payment) member
  have selected := InteractionCastSelection.expanded_member_spell g (.CastPaid i payment) trivial members
  obtain ⟨hi,eligible,payable,nondamage⟩ := InteractionCastSelection.paid _ _ _ _ _ i payment selected
  obtain ⟨next,paid⟩ := InteractionCastSelection.payment _ payment _ payable
  have cost : (InteractionActivation.seat g).hand.val[i.val]! = (InteractionActivation.seat g).hand.val[i.val]'hi := by
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  have total := ActivatedInventory.seat_total decks g h.structural.inventory g.actor
  rw [InteractionInventory.actor_seat] at total
  have hand : (InteractionActivation.seat g).hand.length ≤ 40 := by omega
  have card : ((InteractionActivation.seat g).hand.val[i.val]'hi).val < 52 := by
    apply ActivatedInventory.supported_legacy decks g h.structural.inventory h.structural.legacy g.actor
    have present := List.getElem_mem hi
    simp [ActivatedInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat]
  have stack : g.stack.length ≤ 80 := by
    have bound := h.potential
    simp only [ActivatedPotential.Budget,ActivatedPotential.potential] at bound
    omega
  apply WP.spec_mono (InteractionCasting.creature_cast g i payment next actions live
    (h.structural.protocol.owner priority) actual offered hand hi (by omega) stack
    (by simpa only [cost] using paid))
  rintro ⟨result,r⟩ ⟨ok,hand,stack,hh,hs,frame⟩
  have effect : CastEffect g i payment .None r := by
    refine ⟨hand,stack,next,?_,?_,?_,?_⟩
    · simpa using paid
    · simpa using hh
    · rw [← cost] at hs
      simpa using hs
    · simpa using frame
  exact ⟨ok,ActivatedCasting.preserves decks g r i payment .None h (by simpa using hi) effect,effect⟩

@[step] theorem targeted (decks : Player → cards.Deck) (g : Game) (h : ActivatedInvariant.Domain decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (member : Action.CastTargeted i payment targets ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.CastTargeted i payment targets) ⦃ r => r.1 = .Ok () ∧
      ActivatedInvariant.Domain decks r.2 ∧ CastEffect g i payment targets r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g h.structural.inventory h.structural.identities h.structural.legacy h.structural.triggers_empty live priority)
  have offered : (.CastTargeted i payment targets) ∈ actions.val := by simpa only [order] using member
  have members := ActivatedMenuMembership.member decks g h.structural.inventory h.structural.legacy (.CastTargeted i payment targets) member
  have selected := InteractionCastSelection.expanded_member_spell g (.CastTargeted i payment targets) trivial members
  obtain ⟨hi,eligible,payable,announced⟩ := InteractionCastSelection.targeted _ _ _ _ _ i payment targets selected
  obtain ⟨next,paid⟩ := InteractionCastSelection.payment _ payment _ payable
  have cost : (InteractionActivation.seat g).hand.val[i.val]! = (InteractionActivation.seat g).hand.val[i.val]'hi := by
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  have total := ActivatedInventory.seat_total decks g h.structural.inventory g.actor
  rw [InteractionInventory.actor_seat] at total
  have hand : (InteractionActivation.seat g).hand.length ≤ 40 := by omega
  have card : ((InteractionActivation.seat g).hand.val[i.val]'hi).val < 52 := by
    apply ActivatedInventory.supported_legacy decks g h.structural.inventory h.structural.legacy g.actor
    have present := List.getElem_mem hi
    simp [ActivatedInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat]
  have stack : g.stack.length ≤ 80 := by
    have bound := h.potential
    simp only [ActivatedPotential.Budget,ActivatedPotential.potential] at bound
    omega
  apply WP.spec_mono (InteractionCasting.targeted_cast g i payment next targets actions live
    (h.structural.protocol.owner priority) actual offered hand hi (by omega) stack
    (by simpa only [cost] using paid))
  rintro ⟨result,r⟩ ⟨ok,hand,stack,hh,hs,frame⟩
  have effect : CastEffect g i payment targets r := by
    refine ⟨hand,stack,next,?_,?_,?_,?_⟩
    · simpa using paid
    · simpa using hh
    · rw [← cost] at hs
      simpa using hs
    · simpa using frame
  exact ⟨ok,ActivatedCasting.preserves decks g r i payment targets h (by simpa using hi) effect,effect⟩

#print axioms paid
#print axioms targeted
end ActivatedCastLegal
