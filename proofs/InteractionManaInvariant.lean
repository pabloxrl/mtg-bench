import InteractionCastInvariant
import InteractionManaState
import AdvancedGameDomain
import SpellManaPreservation

open Aeneas Aeneas.Std mtg_engine
namespace InteractionManaInvariant
open DeploymentAPI

theorem no_cast (hand : List cards.Card) (pool : interaction.ManaPool)
    (timing : Bool) (targets : List Target) (count : Nat) (id : U8) :
    ¬InteractionHandCastMenu.HandAction hand pool timing targets count (.ActivateMana id) := by
  rintro ⟨index,hb,hi,eligible,pay,payable,member⟩
  unfold InteractionCardCastMenu.cardChoices at member
  cases hab : (Mana.facts hand[index.val]!).ability <;> simp only [hab] at member
  all_goals
    simp [InteractionSpellCastMenu.casts,InteractionTargetMenu.choices,
      InteractionTargetMenu.seconds] at member
  all_goals try (split at member)
  all_goals try (split_ifs at member)
  all_goals simp_all [InteractionTargetMenu.choices,InteractionTargetMenu.seconds]

theorem source {g id} (member : InteractionMainMenu.Member g (.ActivateMana id)) :
    Action.ActivateMana id ∈ InteractionManaMenu.menu (InteractionActivation.pool g)
      (InteractionActivation.seat g).board.val := by
  rcases member with land | cast | mana | pass | concede
  · obtain ⟨i,impossible⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
    cases impossible
  · exact False.elim (no_cast _ _ _ _ _ id cast)
  · simpa only [activation_seat,seat_at] using mana
  · cases pass
  · cases concede

theorem abstract_activation (g : Game) (n : Usize) (next : interaction.ManaPool) :
    TwoDeck.abstract {g with
      seats := g.seats.set (OpeningTransition.actorIndex g.actor)
        (Deployment.tapSeat (InteractionActivation.seat g) [n.val]),
      mana := g.mana.set (OpeningTransition.actorIndex g.actor) next,
      priority := {g.priority with passed := false}} =
      InteractionManaState.activate (TwoDeck.abstract g) n.val (InteractionMana.amounts next) := by
  cases actor : g.actor <;>
    simp [TwoDeck.abstract,InteractionManaState.activate,InteractionManaState.tapSeat,
      TwoDeck.seat,TwoDeck.atPlayer,TwoDeck.player,actor,OpeningTransition.actorIndex,
      InteractionActivation.seat,Deployment.tapSeat,Array.set_val_eq,
      InteractionMana.amounts]
  all_goals
    constructor <;> funext p <;> cases p <;> simp [DeploymentInvariant.abstract_tapped]

/-- A legal mana source changes its own tapped flag and pool, preserving all turn invariants. -/
def Effect (g : Game) (id : U8) (r : Game) : Prop :=
  ∃ (n : Usize) (p : Permanent) (next : interaction.ManaPool),
    (InteractionActivation.seat g).board.val[n.val]? = some p ∧ p.id = id ∧
    InteractionManaMenu.available (InteractionActivation.pool g) p ∧
    InteractionMana.amounts next = (InteractionMana.amounts (InteractionActivation.pool g)).set
      (InteractionManaMenu.kind p.card).val
      ((InteractionMana.amounts (InteractionActivation.pool g))[(InteractionManaMenu.kind p.card).val]! + 1) ∧
    r = {g with
      seats := g.seats.set (OpeningTransition.actorIndex g.actor)
        (Deployment.tapSeat (InteractionActivation.seat g) [n.val]),
      mana := g.mana.set (OpeningTransition.actorIndex g.actor) next,
      priority := {g.priority with passed := false}}

@[step] theorem effect {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (id : U8) (member : Action.ActivateMana id ∈ actions.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ Effect g id r.2 ⦄ := by

  have menu := InteractionCastInvariant.menu h.toInv live priority
  rw [actual,WP.spec_ok] at menu
  have offered := source (SpellMenuMembership.ordinary g (.ActivateMana id) (menu _ member) (by intros; simp))
  have bound : (InteractionActivation.seat g).board.length ≤ 40 := by
    simpa [TwoDeck.abstract,TwoDeck.seat,activation_seat,seat_at] using
      (h.valid.1 (TwoDeck.player g.actor)).2.2.2.2.2.1
  have cards : ∀ p ∈ (InteractionActivation.seat g).board.val, p.card.val < 52 := by
    intro p hp
    apply ((h.valid.1 (TwoDeck.player g.actor)).2.2.2.2.2.2 (TwoDeck.permanent p) ?_).1
    exact List.mem_map.mpr ⟨p,by simpa [activation_seat,seat_at] using hp,rfl⟩
  have unique : ∀ p ∈ (InteractionActivation.seat g).board.val,
      ∀ q ∈ (InteractionActivation.seat g).board.val, p.id = q.id → p = q := by
    intro p hp q hq same
    apply AdvancedGameDomain.unique h.toInv g.actor g.actor p q
    · cases a : g.actor <;> simpa [InteractionActivation.seat,AdvancedResolve.seatAt,
        OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,a] using hp
    · cases a : g.actor <;> simpa [InteractionActivation.seat,AdvancedResolve.seatAt,
        OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,a] using hq
    · exact congrArg UScalar.val same
  apply WP.spec_mono (Deployment.activate_mana_refines g id actions live
    (InteractionWaitInvariant.holder h.toInv phase priority) actual member bound cards unique offered)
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

@[step] theorem activates_detailed {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (id : U8) (member : Action.ActivateMana id ∈ actions.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ∧
      ∃ (n : Usize) (next : interaction.ManaPool), r.2 = {g with
        seats := g.seats.set (OpeningTransition.actorIndex g.actor)
          (Deployment.tapSeat (InteractionActivation.seat g) [n.val]),
        mana := g.mana.set (OpeningTransition.actorIndex g.actor) next,
        priority := {g.priority with passed := false}} ⦄ := by
  have menu := InteractionCastInvariant.menu h.toInv live priority
  rw [actual,WP.spec_ok] at menu
  have offered := source (SpellMenuMembership.ordinary g (.ActivateMana id) (menu _ member) (by intros; simp))
  have bound : (InteractionActivation.seat g).board.length ≤ 40 := by
    simpa [TwoDeck.abstract,TwoDeck.seat,activation_seat,seat_at] using
      (h.valid.1 (TwoDeck.player g.actor)).2.2.2.2.2.1
  have cards : ∀ p ∈ (InteractionActivation.seat g).board.val, p.card.val < 52 := by
    intro p hp
    apply ((h.valid.1 (TwoDeck.player g.actor)).2.2.2.2.2.2 (TwoDeck.permanent p) ?_).1
    exact List.mem_map.mpr ⟨p,by simpa [activation_seat,seat_at] using hp,rfl⟩
  have unique : ∀ p ∈ (InteractionActivation.seat g).board.val,
      ∀ q ∈ (InteractionActivation.seat g).board.val, p.id = q.id → p = q := by
    intro p hp q hq same
    apply AdvancedGameDomain.unique h.toInv g.actor g.actor p q
    · cases a : g.actor <;> simpa [InteractionActivation.seat,AdvancedResolve.seatAt,
        OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,a] using hp
    · cases a : g.actor <;> simpa [InteractionActivation.seat,AdvancedResolve.seatAt,
        OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,a] using hq
    · exact congrArg UScalar.val same
  obtain ⟨chosen,hchosen,identity,available⟩ := (InteractionManaMenu.menu_membership _ _ _).mp offered
  apply WP.spec_mono (Deployment.activate_mana_refines g id actions live
    (InteractionWaitInvariant.holder h.toInv phase priority) actual member bound cards unique offered)
  rintro ⟨result,r⟩ ⟨ok,n,p,next,lookup,identity',pool,frame⟩
  obtain ⟨index,value⟩ := List.getElem?_eq_some_iff.mp lookup
  have same := unique p (List.mem_of_getElem? lookup) chosen hchosen (identity'.trans identity.symm)
  have land : TwoDeck.land p.card.val := by
    have physicalLand := available.1
    simpa only [same,TwoDeck.land] using physicalLand.2
  have hi : n.val < ((TwoDeck.abstract g).seats (TwoDeck.abstract g).actor).board.length := by
    simpa [TwoDeck.abstract,TwoDeck.seat,activation_seat,seat_at] using index
  have selected : TwoDeck.land (((TwoDeck.abstract g).seats (TwoDeck.abstract g).actor).board[n.val]).card := by
    simpa [TwoDeck.abstract,TwoDeck.seat,activation_seat,seat_at,TwoDeck.permanent,
      ← value] using land
  refine ⟨ok,?_,n,next,frame⟩
  rw [frame]
  refine ⟨⟨?_,?_,?_,?_,h.triggers_empty,SpellManaPreservation.plain g n.val h.plain,h.legacy⟩,?_,?_⟩
  · rw [abstract_activation]
    apply InteractionManaState.valid h.valid ?_ _ _ hi selected
    cases hp : g.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase]
  · rw [abstract_activation]
    exact InteractionManaState.budget h.budget _ _
  · rw [abstract_activation]
    exact InteractionManaState.clock h.clock _ _
  · exact SpellResourceAllocation.seats_eq _ _ (SpellManaPreservation.resources g n.val h.resources) rfl
  · rw [abstract_activation]
    exact InteractionManaState.draws h.draws _ _

  · exact SpellBoardTypes.seats_eq _ _ (SpellManaPreservation.permanents g n.val h.permanents) rfl

@[step] theorem activates {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (id : U8) (member : Action.ActivateMana id ∈ actions.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  apply WP.spec_mono (activates_detailed h phase priority live actions actual id member)
  exact fun _ hr => ⟨hr.1,hr.2.1⟩

end InteractionManaInvariant
