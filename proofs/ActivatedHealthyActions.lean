import ActivatedHealthyPass

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedHealthy
open OpeningTransition

theorem board_replaced (g : Game) (s : Seat) (h : Valid g)
    (board : ∀ p ∈ s.board.val, Object p) :
    Valid {g with seats := g.seats.set (actorIndex g.actor) s} := by
  intro i
  fin_cases i <;> cases actor : g.actor <;> simp [actorIndex,actor,Array.set_val_eq]
  all_goals first | exact board | exact h 0 | exact h 1

theorem actor_board (g : Game) (h : Valid g) : ∀ p ∈ (DeploymentAPI.seat g).board.val, Object p := by
  cases actor : g.actor <;> simpa [DeploymentAPI.seat,OpeningRound.get,actorFin,actor] using h (actorFin g.actor)

theorem cast (g r : Game) (h : Valid g) (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (effect : ActivatedPriorityEffect.Cast g i payment targets r) : Valid r := by
  obtain ⟨hand,stack,next,_,_,_,_,rfl⟩ := effect
  exact board_replaced g _ h (actor_board g h)

theorem activation (g r : Game) (h : Valid g) (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (effect : ActivatedAnnounceEffect.Effect g id payment targets r) : Valid r := by
  obtain ⟨p,ability,paid,index,stack,member,_,_,_,_,_,_,rfl⟩ := effect
  exact ActivatedBoardFrames.committed g p index paid stack Object stable h member

theorem tapped (board : List Permanent) (payment : List Nat) (h : ∀ p ∈ board, Object p) :
    ∀ p ∈ Deployment.tapped board payment, Object p := by
  intro p hp
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hp
  have bound : i < board.length := by simpa using hi
  rw [Deployment.tapped_get board payment i bound] at eq
  rw [← eq]
  split <;> exact h board[i] (List.getElem_mem bound)

theorem mana (g r : Game) (h : Valid g) (id : U8)
    (effect : InteractionManaInvariant.Effect g id r) : Valid r := by
  obtain ⟨n,p,next,_,_,_,_,rfl⟩ := effect
  apply board_replaced g _ h
  simp only [Deployment.tapSeat,alloc.vec.Vec.from_val]
  apply tapped
  simpa only [DeploymentAPI.activation_seat] using actor_board g h

theorem attack (g r : Game) (h : Valid g) (id : U8)
    (effect : ActivatedActionSpec.Effect g (.Attack id) r) : Valid r := by
  obtain ⟨n,p,board,combat,_,selected,_,objects,_,rfl⟩ := effect
  apply board_replaced g _ h
  rw [objects]
  intro q hq
  rcases List.mem_or_eq_of_mem_set hq with old | changed
  · exact actor_board g h q old
  · rw [changed]
    exact actor_board g h p (List.mem_of_getElem? selected)

theorem discarded (g : Game) (hand graveyard : alloc.vec.Vec cards.Card) (h : Valid g) :
    Valid (TurnAPI.discarded g hand graveyard) :=
  board_replaced g _ h (actor_board g h)

theorem land (g r : Game) (h : Valid g) (i : Usize)
    (selected : TwoDeck.land (DeploymentAPI.seat g).hand.val[i.val]!.val)
    (effect : DeploymentAPI.Effect g i true [] r) : Valid r := by
  obtain ⟨_,_,hand,board,next,_,objects,_,rfl⟩ := effect
  apply allocated g g.actor _ (DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!) h ?_ ?_
  · exact ⟨Or.inl selected,Or.inl selected⟩
  · simpa only [DeploymentAPI.seat_at] using objects

@[step] theorem land_action (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (h : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (i : Usize) (member : Action.PlayLand i ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => Valid r.2 ⦄ := by
  have total := ActivatedInventory.seat_total decks g domain.structural.inventory g.actor
  rw [InteractionInventory.actor_seat] at total
  obtain ⟨_,_,card,chosen,isLand⟩ := SpellLandSelection.selected g i (by omega)
    (by simpa [SpellLegalMenu.menu,point] using member)
  have registered : card.val < 52 := by
    apply ActivatedInventory.supported_legacy decks g domain.structural.inventory domain.structural.legacy g.actor card
    simp only [ActivatedInventory.inventory,InteractionInventory.seatCards,List.mem_append]
    apply Or.inl
    apply Or.inl
    apply Or.inl
    apply Or.inl
    simpa only [InteractionInventory.actor_seat] using List.mem_of_getElem? chosen
  have typed := (InteractionLandMenu.land_iff card registered).mp isLand
  have index := (List.getElem?_eq_some_iff.mp chosen).1
  have same := (List.getElem?_eq_some_iff.mp chosen).2
  apply WP.spec_mono (ActivatedBasicEffect.land decks g i domain live phase point member)
  intro r result
  apply land g r.2 h i ?_ result.2
  simpa only [← DeploymentAPI.activation_seat,getElem!_pos (InteractionActivation.seat g).hand.val i.val index,same] using typed

#print axioms land_action
#print axioms cast
#print axioms activation
#print axioms mana
#print axioms attack
#print axioms discarded
end ActivatedHealthy
