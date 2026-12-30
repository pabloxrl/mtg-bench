import ManaView

open Aeneas Aeneas.Std mtg_engine
namespace ManaSourceTransport
open ManaView ManaObservation

theorem eligible {g id r} (h : InteractionManaInvariant.Effect g id r) :
    ∃ (n : Usize), n.val < (InteractionActivation.seat g).board.val.length ∧
      Mana.availableAt (InteractionActivation.seat g).board.val n.val = true := by
  obtain ⟨n,p,next,lookup,identity,available,pool,frame⟩ := h
  refine ⟨n,(List.getElem?_eq_some_iff.mp lookup).1,?_⟩
  change Option.any Mana.available ((InteractionActivation.seat g).board.val[n.val]?) = true
  rw [lookup]
  exact (InteractionDecisionProjection.available_iff _ _).mp available |>.1

/-- The selected physical source identities produce the same immutable color.
    Mixed-color alternatives are equivalent only within this typed boundary. -/
def SourceMatch (g : Game) (left : U8) (h : Game) (right : U8) : Prop :=
  ∀ p ∈ (InteractionActivation.seat g).board.val, p.id = left → Mana.available p = true →
    ∀ q ∈ (InteractionActivation.seat h).board.val, q.id = right → Mana.available q = true →
      (Mana.facts p.card).color = (Mana.facts q.card).color

/-- The original monochrome decks retain interchangeability of every offered
    source. The mixed fixture uses the explicit same-color source relation. -/
theorem monochrome {decks g} (domain : DeploymentInvariant.Inv decks g)
    (mono : DeploymentInvariant.Monochrome (decks (TwoDeck.player g.actor))) (left right : U8) :
    SourceMatch g left g right := by
  have sources := actor_monocolor domain mono
  intro p hp identity available q hq identity' available'
  have land (r : Permanent) (hr : Mana.available r = true) :
      r.card.val = 0 ∨ r.card.val = 7 ∨ r.card.val = 19 ∨ r.card.val = 37 := by
    exact (by simpa [Mana.available,or_assoc] using (Bool.and_eq_true_iff.mp hr).1 : r.token = none ∧ (r.card.val = 0 ∨ r.card.val = 7 ∨ r.card.val = 19 ∨ r.card.val = 37)).2
  have memp : p ∈ ManaGame.boardAt g g.actor := by simpa [ManaGame.boardAt,TurnCleanup.seatAt,
    InteractionCleanup.seatAt,InteractionInventory.actor_seat] using hp
  have memq : q ∈ ManaGame.boardAt g g.actor := by simpa [ManaGame.boardAt,TurnCleanup.seatAt,
    InteractionCleanup.seatAt,InteractionInventory.actor_seat] using hq
  exact (sources p memp (land p available)).trans (sources q memq (land q available')).symm

/-- Physical conservation gives monochrome source agreement even after terminal
    actions and captured ability snapshots; snapshots are not additional cards. -/
theorem physical_monochrome {decks g} (domain : ActivatedInvariant.Domain decks g)
    (mono : DeploymentInvariant.Monochrome (decks g.actor)) (left right : U8) :
    SourceMatch g left g right := by
  have color : ∀ p ∈ (InteractionActivation.seat g).board.val,
      (Mana.facts p.card).color = TwoDeck.deckColor (decks g.actor) := by
    intro p member
    apply DeploymentInvariant.deck_color _ mono
    have deck_map : (Foundation.deckList (decks g.actor)).map (fun c => c.val) = TwoDeck.deck (decks g.actor) := by
      cases decks g.actor <;> simp [Foundation.deckList,TwoDeck.deck,List.range_succ]
    rw [← deck_map]
    apply List.mem_map.mpr
    refine ⟨p.card,(domain.structural.inventory g.actor).mem_iff.mp ?_,rfl⟩
    simp only [ActivatedInventory.inventory,InteractionInventory.seatCards,List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨p,by simpa only [InteractionInventory.actor_seat] using member,rfl⟩))
  intro p hp identity available q hq identity' available'
  exact (color p hp).trans (color q hq).symm

/-- Corresponding explicit activations may use different interchangeable source
IDs. Both are actual legal-source effects and preserve the complete comparison
relation, including the exact resulting colored pools and priority state. -/
theorem activation {decks g h ga hb left right}
    (domain : InterfaceSafety.Domain decks g) (e : Same g h)
    (matching : SourceMatch g left h right)
    (a : InteractionManaInvariant.Effect g left ga)
    (b : InteractionManaInvariant.Effect h right hb) : Same ga hb := by
  obtain ⟨i,p,next,lookup,identity,available,amounts,frame⟩ := a
  obtain ⟨j,q,next',lookup',identity',available',amounts',frame'⟩ := b
  have bounds := (List.getElem?_eq_some_iff.mp lookup).1
  have bounds' := (List.getElem?_eq_some_iff.mp lookup').1
  have flag : Mana.available p = true := ((InteractionDecisionProjection.available_iff _ _).mp available).1
  have flag' : Mana.available q = true := ((InteractionDecisionProjection.available_iff _ _).mp available').1
  have source : Mana.availableAt (InteractionActivation.seat g).board.val i.val = true := by
    change Option.any Mana.available ((InteractionActivation.seat g).board.val[i.val]?) = true
    rw [lookup]; exact flag
  have source' : Mana.availableAt (InteractionActivation.seat h).board.val j.val = true := by
    change Option.any Mana.available ((InteractionActivation.seat h).board.val[j.val]?) = true
    rw [lookup']; exact flag'
  have color := matching p (List.mem_of_getElem? lookup) identity flag q (List.mem_of_getElem? lookup') identity' flag'
  have kind : InteractionManaMenu.kind p.card = InteractionManaMenu.kind q.card := by
    unfold InteractionManaMenu.kind
    rw [color]
  have pools : next = next' := by
    apply InteractionPaymentComplete.amounts_injective
    rw [amounts,amounts',kind,pool_same e]
  have before : Equivalent (InteractionActivation.seat g).board.val (InteractionActivation.seat h).board.val := by
    have relation := e.boards g.actor
    have actors := e.actor
    cases ga : g.actor <;> cases hb : h.actor <;>
      simp_all [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,
        InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player]
  have equivalent : Equivalent
      (Deployment.tapped (InteractionActivation.seat g).board.val [i.val])
      (Deployment.tapped (InteractionActivation.seat h).board.val [j.val]) := by
    have selected : ∀ n ∈ [i.val], n < (InteractionActivation.seat g).board.val.length ∧
        Mana.availableAt (InteractionActivation.seat g).board.val n = true := by
      intro n member; simpa using List.mem_singleton.mp member ▸ And.intro bounds source
    have selected' : ∀ n ∈ [j.val], n < (InteractionActivation.seat h).board.val.length ∧
        Mana.availableAt (InteractionActivation.seat h).board.val n = true := by
      intro n member; simpa using List.mem_singleton.mp member ▸ And.intro bounds' source'
    constructor
    · rw [tapped_board _ _ selected,tapped_board _ _ selected']
      exact before.1
    · rw [ManaGame.ready_tapped _ _ (by simp) selected,ManaGame.ready_tapped _ _ (by simp) selected']
      rw [before.2]
      rfl
  have colors_before : ManaColorResources.Equivalent (InteractionActivation.seat g).board.val
      (InteractionActivation.seat h).board.val := by
    have relation := e.colors g.actor
    have actors := e.actor
    cases ga : g.actor <;> cases hb : h.actor <;>
      simp_all [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,
        InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player]
  have colors_after := ManaColorResources.activation colors_before lookup lookup' flag flag' color
  rw [frame,frame']
  refine {
    actor := e.actor,active := e.active,turn := e.turn,phase := e.phase,rng := e.rng,
    nextId := e.nextId,land := e.land,combat := e.combat,kept := e.kept,
    declarations := e.declarations,mulligans := e.mulligans,bottom := e.bottom,outcome := e.outcome,
    first_step := e.first_step,early := e.early,priority_point := e.priority_point,
    priority := by rw [e.priority],mana := by rw [e.mana,e.actor,pools],stack := e.stack,triggers := e.triggers,
    life := ?_,hand := ?_,library := ?_,graveyard := ?_,boards := ?_,colors := ?_}
  all_goals
    intro player
    have life := e.life player
    have hand := e.hand player
    have library := e.library player
    have grave := e.graveyard player
    have board := e.boards player
    have colors := e.colors player
    cases actor : g.actor <;> cases player <;>
      simp_all [TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,InteractionActivation.seat,
        Deployment.tapSeat,TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,
        Array.set_val_eq,← e.actor]

end ManaSourceTransport
