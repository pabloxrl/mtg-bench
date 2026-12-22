import ManaSourceTransport
import ManaColorChoices

open Aeneas Aeneas.Std mtg_engine
namespace ManaSourceChoices
open ManaView

theorem offered {g actions id} (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (menu : InterfaceMenu.Menu g actions)
    (source : Action.ActivateMana id ∈ InteractionManaMenu.menu (InteractionActivation.pool g)
      (InteractionActivation.seat g).board.val) : Action.ActivateMana id ∈ actions := by
  cases point : g.priority_point with
  | some window =>
    simp only [InterfaceMenu.Menu,live,point,Option.isSome_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
    rw [menu]
    simp only [SpellGameMenu.priority,List.filter_append,ManaView.filter_mana,List.mem_append]
    exact Or.inl (Or.inl (Or.inl source))
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    have source' := source
    rw [← InteractionInventory.actor_seat] at source'
    rcases phase with phase | phase
    all_goals
      simp only [InterfaceMenu.Menu,live,point,phase,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
      rw [menu]
      simp only [DeploymentMenus.menu,SpellMainMenu.menu,List.mem_append]
      exact Or.inl (Or.inr source')

theorem matching {decks decks' g h} (domain : ActivatedInvariant.Domain decks g)
    (domain' : ActivatedInvariant.Domain decks' h) (p q : Permanent)
    (member : p ∈ (InteractionActivation.seat g).board.val)
    (member' : q ∈ (InteractionActivation.seat h).board.val)
    (color : (Mana.facts p.card).color = (Mana.facts q.card).color) :
    ManaSourceTransport.SourceMatch g p.id h q.id := by
  intro a ha identity available b hb identity' available'
  have same : a = p := InteractionIdentity.board_unique g domain.structural.identities g.actor a
    (by simpa only [InteractionInventory.actor_seat] using ha) p
    (by simpa only [InteractionInventory.actor_seat] using member) identity
  have same' : b = q := InteractionIdentity.board_unique h domain'.structural.identities h.actor b
    (by simpa only [InteractionInventory.actor_seat] using hb) q
    (by simpa only [InteractionInventory.actor_seat] using member') identity'
  simpa only [same,same'] using color

/-- The selected witness is both an actual offered action and a matching-color
    source. The initialized domains supply identity uniqueness. -/
theorem corresponding {decks decks' g h id r actions} (same : Same g h)
    (domain : ActivatedInvariant.Domain decks g) (domain' : ActivatedInvariant.Domain decks' h)
    (live : h.outcome = none) (priority : InteractionInvariant.HasPriority h)
    (menu : InterfaceMenu.Menu h actions) (effect : InteractionManaInvariant.Effect g id r) :
    ∃ other, Action.ActivateMana other ∈ actions ∧ ManaSourceTransport.SourceMatch g id h other := by
  obtain ⟨index,p,next,lookup,identity,available,amounts,frame⟩ := effect
  have colors : ManaColorResources.Equivalent (InteractionActivation.seat g).board.val
      (InteractionActivation.seat h).board.val := by
    have colors := same.colors g.actor
    have actor := same.actor
    cases ga : g.actor <;> cases hb : h.actor <;>
      simp_all [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,
        InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player]
  obtain ⟨q,member,available',color,raw⟩ := ManaColorChoices.corresponding colors (List.mem_of_getElem? lookup) available
  have actual : Action.ActivateMana q.id ∈ actions := by
    apply offered live priority menu
    simpa only [pool_same same] using raw
  have matched := matching domain domain' p q (List.mem_of_getElem? lookup) member color.symm
  exact ⟨q.id,actual,by simpa only [identity] using matched⟩

end ManaSourceChoices
