import ActivatedPassEffect

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedBasicEffect
open InteractionActivation

@[step] theorem mana (decks : Player → cards.Deck) (g : Game) (id : U8)
    (domain : ActivatedInvariant.Domain decks g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g)
    (member : Action.ActivateMana id ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ InteractionManaInvariant.Effect g id r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  have listed : Action.ActivateMana id ∈ actions.val := by simpa only [order] using member
  have menu := ActivatedMenuMembership.member decks g domain.structural.inventory domain.structural.legacy (.ActivateMana id) member
  have offered := InteractionManaInvariant.source (SpellMenuMembership.ordinary g (.ActivateMana id) menu (by intros; simp))
  have count := ActivatedInventory.seat_total decks g domain.structural.inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  have cards : ∀ p ∈ (seat g).board.val, p.card.val < 52 := by
    intro p hp
    apply ActivatedInventory.supported_legacy decks g domain.structural.inventory domain.structural.legacy g.actor
    simp [ActivatedInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))
  have unique : ∀ p ∈ (seat g).board.val, ∀ q ∈ (seat g).board.val, p.id = q.id → p = q := by
    simpa only [InteractionInventory.actor_seat] using InteractionIdentity.board_unique g domain.structural.identities g.actor
  apply WP.spec_mono (Deployment.activate_mana_refines g id actions live
    (domain.structural.protocol.owner priority) actual listed (by omega) cards unique offered)
  rintro r ⟨ok,n,p,next,lookup,identity,pool,frame⟩
  have choice := offered
  simp only [InteractionManaMenu.menu,List.mem_flatMap] at choice
  obtain ⟨q,hq,action⟩ := choice
  split at action
  · rename_i available
    have same : id = q.id := by simpa using action
    have equal : p = q := unique p (List.mem_of_getElem? lookup) q hq (identity.trans same)
    exact ⟨ok,n,p,next,lookup,identity,equal ▸ available,pool,frame⟩
  · simp at action

@[step] theorem land (decks : Player → cards.Deck) (g : Game) (i : Usize)
    (domain : ActivatedInvariant.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.PlayLand i ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ DeploymentAPI.Effect g i true [] r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := Or.inr phase
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  have offered : Action.PlayLand i ∈ actions.val := by simpa only [order] using member
  have count := ActivatedInventory.seat_total decks g domain.structural.inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  obtain ⟨timing,unused,card,selected,land⟩ := SpellLandSelection.selected g i (by omega)
    (by simpa [SpellLegalMenu.menu,point] using member)
  have hi : i.val < (seat g).hand.length := (List.getElem?_eq_some_iff.mp selected).1
  have fresh := ActivatedLand.fresh_hand decks g domain.structural.inventory domain.structural.allocation (by omega)
  apply WP.spec_mono (InteractionLand.plays g i actions live (domain.structural.protocol.owner priority)
    actual offered (by omega) hi (by omega) (by omega))
  rintro r ⟨ok,hand,board,next,cards,objects,nextId,state⟩
  refine ⟨ok,rfl,rfl,hand,board,next,?_,?_,nextId,?_⟩
  · simpa only [← DeploymentAPI.activation_seat] using cards
  · simpa only [← DeploymentAPI.activation_seat,DeploymentAPI.entry,getElem!_pos (seat g).hand.val i.val hi] using objects
  · simpa only [← DeploymentAPI.activation_seat] using state

#print axioms mana
#print axioms land
end ActivatedBasicEffect
