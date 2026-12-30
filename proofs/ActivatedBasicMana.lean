import ActivatedInvariant
import ActivatedMenuMembership
import InteractionManaInvariant

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedBasicMana
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu ActivatedPotential

/-- The legacy basic-land action commits the same tap and pool frame as a
    typed mana activation, while leaving all stack snapshots in place. -/
theorem committed (decks : Player → cards.Deck) (g : Game) (p : Permanent) (index : Usize)
    (next : interaction.ManaPool) (kind : U8)
    (selected : (seat g).board.val[index.val]? = some p) (untapped : p.tapped = false)
    (produced : total next = total (pool g) + 1)
    (domain : ActivatedInvariant.Domain decks g) :
    ActivatedInvariant.Domain decks {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with board := (seat g).board.set index {p with tapped := true}},
      mana := g.mana.set (actorIndex g.actor) next,priority := {g.priority with passed := false}} := by
  let paid : activated.Paid := ⟨next,true⟩
  have inventory := ActivatedInventory.committed g p index .None (.Mana kind 1#u16) paid g.stack selected rfl
  have ids := ActivatedInventory.committed_identities g p index paid g.stack selected
  have present : p ∈ (seat g).board.val := List.mem_of_getElem? selected
  have bound := ActivatedBoardFrames.committed g p index paid g.stack ActivatedBoardFrames.Bounds
    ActivatedBoardFrames.bounds_stable domain.bounds present
  have budget := ActivatedPotentialFrame.committed g p index paid .None (.Mana kind 1#u16) g.stack selected rfl
    (by simpa [paid,credit,untapped,produced,ActivatedPotentialFrame.added]) domain.potential
  have plain := ActivatedBoardFrames.committed g p index paid g.stack
    (fun q => q.token = none ∧ q.plus_one_counters.val ≤ 0)
    (by intro q tapped h; exact h)
    (fun i q hq => ⟨domain.plain.1 i q hq,domain.plain.2 i q hq⟩) present
  refine ⟨⟨?_,?_,?_,domain.structural.payload,?_,domain.structural.triggers_empty,domain.structural.legacy⟩,bound,budget,
    ActivatedResourceFrames.committed g p index paid g.stack selected domain.resource,
    ⟨fun i q hq => (plain i q hq).1,fun i q hq => (plain i q hq).2⟩⟩
  · intro player
    exact (inventory player) ▸ domain.structural.inventory player
  · have same : InteractionIdentity.ids {g with
        seats := g.seats.set (actorIndex g.actor) {seat g with board := (seat g).board.set index {p with tapped := true}},
        mana := g.mana.set (actorIndex g.actor) next,priority := {g.priority with passed := false}} = InteractionIdentity.ids g := by
      have one := congrArg (List.map UScalar.val) (ids .One)
      have two := congrArg (List.map UScalar.val) (ids .Two)
      simpa [InteractionIdentity.ids,List.map_map,Function.comp_def,TwoDeck.atPlayer,TwoDeck.player,paid] using congrArg₂ List.append one two
    exact ⟨by simpa only [same] using domain.structural.identities.below,
      by simpa only [same] using domain.structural.identities.unique⟩
  · cases actor : g.actor <;>
      simpa [InteractionObjectBudget.Budget,InteractionObjectBudget.used,actorIndex,seat,
        actor,Array.set_val_eq,alloc.vec.Vec.set_val_eq] using domain.structural.allocation
  · exact ⟨domain.structural.protocol.active,domain.structural.protocol.owner⟩

@[step] theorem activates (decks : Player → cards.Deck) (g : Game) (id : U8)
    (domain : ActivatedInvariant.Domain decks g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g)
    (member : Action.ActivateMana id ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain decks r.2 ∧ ActivatedResourceFrames.Frame g r.2 ⦄ := by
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
  obtain ⟨q,present,identity',available⟩ := (InteractionManaMenu.menu_membership _ _ _).mp source
  have same : p = q := unique p (List.mem_of_getElem? selected) q present (identity.trans identity'.symm)
  have untapped : p.tapped = false := by simpa [same] using available.2.1
  have produced : total next = total (pool g) + 1 := by
    have length : (InteractionMana.amounts (pool g)).length = 6 := by simp [InteractionMana.amounts]
    cases color : (Mana.facts p.card).color <;>
      simp [InteractionManaMenu.kind,color] at coordinates
    all_goals simp [total,coordinates,length] <;> omega
  let manaKind : U8 := U8.ofNat (InteractionManaMenu.kind p.card).val (by
    cases color : (Mana.facts p.card).color <;> simp [InteractionManaMenu.kind,color] <;> scalar_tac)
  rw [state]
  refine ⟨ok,committed decks g p index next manaKind selected untapped produced domain,rfl,rfl,rfl,?_,rfl,?_,?_,rfl,rfl,rfl⟩
  · intro j
    fin_cases j <;> cases actor : g.actor <;> simp [seat,actorIndex,actor,Array.set_val_eq]
  · have keys := ActivatedResourceFrames.paid_keys (seat g).board index p true selected
    intro j
    fin_cases j <;> cases actor : g.actor <;>
      simp [seat,actorIndex,actor,Array.set_val_eq] at keys ⊢
    all_goals rw [keys]
  · intro j
    fin_cases j <;> cases actor : g.actor <;> simp [seat,actorIndex,actor,Array.set_val_eq]

#print axioms committed
#print axioms activates
end ActivatedBasicMana
