import SharedLandSpec
import SharedProgressRank

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandProgress
open SharedProgressRank OpeningTransition InteractionActivation
noncomputable section

theorem effect (g r : Game) (index : Usize) (color : cards.Color)
    (inside : index.val < (seat g).hand.length)
    (basic : (Mana.facts ((seat g).hand.val[index.val]'inside)).ability = .BasicMana color)
    (h : DeploymentAPI.Effect g index true [] r) :
    priority r + 30 = priority g ∧ withPass r < withPass g := by
  unfold DeploymentAPI.Effect at h
  rw [← DeploymentAPI.activation_seat] at h
  obtain ⟨_,_,hand,board,next,removed,appended,ids,state⟩ := h
  have tokens := ((List.getElem_cons_eraseIdx_perm inside).map TokenCapacity.card).sum_eq
  have events := ((List.getElem_cons_eraseIdx_perm inside).map EventCapacity.card).sum_eq
  have length := (List.getElem_cons_eraseIdx_perm inside).length_eq
  simp only [List.map_cons,List.sum_cons,← removed] at tokens events
  simp only [List.length_cons,← removed] at length
  rw [_root_.getElem!_pos (seat g).hand.val index.val inside] at appended
  have rank : priority r + 30 = priority g := by
    rw [state]
    cases actor : g.actor <;>
      simp [seat,actorIndex,actor] at basic <;>
      simp [priority,TokenCapacity.remaining,TokenCapacity.seat,EventCapacity.seat,
        futureEvents,SharedPotential.unspent,actorIndex,seat,actor,Array.set_val_eq,
        TwoDeck.atPlayer,TwoDeck.player,alloc.vec.Vec.length,appended,
        DeploymentAPI.entry,TokenCapacity.card,TokenCapacity.board,EventCapacity.card,EventCapacity.board,
        basic,ActivatedPotential.credit] at tokens events length ⊢
    all_goals omega
  refine ⟨rank,?_⟩
  unfold withPass
  split <;> split <;> omega

#print axioms effect

@[step] theorem legal (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlayLand hand ∈ actions.val) :
    Game.apply g g.actor (.PlayLand hand) ⦃ r =>
      withPass r.2 < withPass g ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions (.PlayLand hand) live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have checked := SharedLegalMenu.from_core decks g before.toCore empty live priority
  rw [menu,WP.spec_ok] at checked
  have member : Action.PlayLand hand ∈ SharedLegalMenu.menu g := by simpa only [checked.2] using legal
  have classified := SharedMenuMembership.member decks g before.toCore (.PlayLand hand) member
  have ordinary := SharedMenuMembership.ordinary g (.PlayLand hand) classified (by intros; simp)
  have handBound : (seat g).hand.length ≤ 40 := by
    have count := SharedInventory.total decks g before.inventory g.actor
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,
      InteractionInventory.actor_seat] at count
    change (seat g).hand.val.length ≤ 40
    omega
  obtain ⟨_,card,selected,land,_⟩ := InteractionMainMenu.land_member g hand handBound ordinary
  have inside : hand.val < (seat g).hand.length := (List.getElem?_eq_some_iff.mp selected).1
  have chosen : (seat g).hand.val[hand.val]'inside = card := by
    simpa only [List.getElem?_eq_getElem inside,Option.some.injEq] using selected
  have registered : card.val < 60 := by
    apply SharedInventory.supported decks g before.inventory g.actor
    have present := List.mem_of_getElem? selected
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,InteractionInventory.actor_seat,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl present)))
  obtain ⟨color,definition⟩ := SharedLandCatalog.basic card registered land
  have registered' : ((seat g).hand.val[hand.val]'inside).val < 60 := by rw [chosen]; exact registered
  have definition' : (Mana.facts ((seat g).hand.val[hand.val]'inside)).ability = .BasicMana color := by
    rw [chosen]; exact definition
  apply WP.spec_mono (SharedLandSpec.plays decks g hand actions before protocol priority live menu legal)
  exact fun r h => (effect g r.2 hand color inside definition' h).2

#print axioms legal
end
end SharedLandProgress
