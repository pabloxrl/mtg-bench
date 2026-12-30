import ActivatedTightPriority

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTightAnnouncements
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu ActivatedPotential
open ActivatedTightPriority

@[step] theorem basic_bound (decks : Player → cards.Deck) (g : Game) (id : U8)
    (domain : ActivatedInvariant.Domain decks g) (tight : ActivatedTightDamage.Tight g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g)
    (member : Action.ActivateMana id ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ ActivatedTightDamage.Tight r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  have offered : Action.ActivateMana id ∈ actions.val := by simpa only [order] using member
  have menu := ActivatedMenuMembership.member decks g domain.structural.inventory domain.structural.legacy (.ActivateMana id) member
  have source := InteractionManaInvariant.source (SpellMenuMembership.ordinary g (.ActivateMana id) menu (by intros; simp))
  have count := ActivatedInventory.seat_total decks g domain.structural.inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  have cards : ∀ p ∈ (seat g).board.val, p.card.val < 52 := by
    intro p hp
    apply ActivatedInventory.supported_legacy decks g domain.structural.inventory domain.structural.legacy g.actor
    simp [ActivatedInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))
  have unique : ∀ p ∈ (seat g).board.val, ∀ q ∈ (seat g).board.val, p.id = q.id → p = q := by
    simpa only [InteractionInventory.actor_seat] using InteractionIdentity.board_unique g domain.structural.identities g.actor
  apply WP.spec_mono (InteractionActivation.activates_catalog g id actions live (domain.structural.protocol.owner priority)
    actual offered (by omega) cards unique source)
  intro r result
  obtain ⟨ok,index,p,next,selected,identity,coordinates,state⟩ := result
  have present := List.mem_of_getElem? selected
  have bound := ActivatedBoardFrames.committed g p index (⟨next,true⟩ : activated.Paid) g.stack
    (fun p => p.damage.val ≤ 24) (fun p tapped h => h) tight present
  rw [state]
  exact ⟨ok,bound⟩

@[step] theorem basic (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (id : U8) (member : Action.ActivateMana id ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedLiveDomain.announces decks g domain.live priority live (.ActivateMana id) member (by simp))
    (basic_bound decks g id domain.live.combat.turn.state.core domain.tight live priority member))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem targeted (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (member : Action.CastTargeted i payment targets ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.CastTargeted i payment targets) ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedLiveDomain.announces decks g domain.live priority live (.CastTargeted i payment targets) member (by simp))
    (ActivatedCastLegal.targeted decks g domain.live.combat.turn.state.core priority live i payment targets member))
  intro r h
  exact ⟨h.1.1,h.1.2,cast_frame g r.2 i payment targets domain.tight h.2.2.2⟩

@[step] theorem land_bound (decks : Player → cards.Deck) (g : Game) (i : Usize)
    (domain : ActivatedInvariant.Domain decks g) (tight : ActivatedTightDamage.Tight g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.PlayLand i ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ ActivatedTightDamage.Tight r.2 ⦄ := by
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
  intro r result
  obtain ⟨ok,hand,board,next,cards,objects,nextId,state⟩ := result
  have effect : DeploymentAPI.Effect g i true [] r.2 := by
    refine ⟨rfl,rfl,hand,board,next,?_,?_,nextId,?_⟩
    · simpa only [← DeploymentAPI.activation_seat] using cards
    · simpa only [← DeploymentAPI.activation_seat,DeploymentAPI.entry,getElem!_pos (seat g).hand.val i.val hi] using objects
    · simpa only [← DeploymentAPI.activation_seat] using state
  obtain ⟨_,_,remaining,after,nextId,_,appended,_,frame⟩ := effect
  rw [frame]
  have here : ∀ p ∈ (DeploymentAPI.seat g).board.val, p.damage.val ≤ 24 := by
    cases actor : g.actor <;> simpa [DeploymentAPI.seat,actorIndex,actorFin,OpeningRound.get,actor] using tight (actorFin g.actor)
  have added : ∀ p ∈ after.val, p.damage.val ≤ 24 := by
    intro p hp
    rw [appended] at hp
    rcases List.mem_append.mp hp with old | new
    · exact here p old
    · have eq := List.mem_singleton.mp new
      rw [eq]
      simp [DeploymentAPI.entry]
  refine ⟨ok,?_⟩
  intro j
  fin_cases j <;> cases actor : g.actor <;>
    simp [DeploymentAPI.seat,actorIndex,actorFin,OpeningRound.get,actor,Array.set_val_eq]
  all_goals first | exact added | exact tight 0 | exact tight 1

@[step] theorem land (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (i : Usize) (member : Action.PlayLand i ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedLiveDomain.announces decks g domain.live (Or.inr phase) live (.PlayLand i) member (by simp))
    (land_bound decks g i domain.live.combat.turn.state.core domain.tight live phase point member))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

#print axioms land
#print axioms land_bound
#print axioms basic_bound
#print axioms basic
#print axioms targeted
end ActivatedTightAnnouncements
