import ActivatedFrames
import ActivatedComposition

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResolutionInvariant

/-- Drawing redistributes hand/library; effects and lethal cleanup redistribute
    board/grave. Ability resolution allocates no new physical object. -/
theorem allocation (decks : Player → cards.Deck) (g r : Game)
    (before : ActivatedInventory.Conserved decks g) (after : ActivatedInventory.Conserved decks r)
    (budget : InteractionObjectBudget.Budget g)
    (frame : SpellAllocation.Retained g r ∧ r.next_id = g.next_id ∧ r.stack = g.stack) :
    InteractionObjectBudget.Budget r := by
  have old0 := ActivatedInventory.seat_total decks g before .One
  have old1 := ActivatedInventory.seat_total decks g before .Two
  have new0 := ActivatedInventory.seat_total decks r after .One
  have new1 := ActivatedInventory.seat_total decks r after .Two
  have rem0 := frame.1 0
  have rem1 := frame.1 1
  rw [frame.2.2] at new0 new1
  simp only [TwoDeck.atPlayer,TwoDeck.player] at old0 old1 new0 new1
  change r.seats[0].hand.length + r.seats[0].library.length = g.seats[0].hand.length + g.seats[0].library.length at rem0
  change r.seats[1].hand.length + r.seats[1].library.length = g.seats[1].hand.length + g.seats[1].library.length at rem1
  unfold InteractionObjectBudget.Budget InteractionObjectBudget.used at budget ⊢
  rw [frame.2.1]
  simp only [alloc.vec.Vec.length] at *
  omega

theorem identities (g r : Game) (fresh : InteractionIdentity.Fresh g)
    (nextId : r.next_id = g.next_id) (objects : (SpellObjects.keys r).Sublist (SpellObjects.keys g)) :
    InteractionIdentity.Fresh r := by
  apply InteractionIdentity.retained g r fresh nextId
  simpa [InteractionIdentity.ids,SpellObjects.keys,SpellObjects.key,List.map_append,List.map_map,Function.comp_def]
    using objects.map Prod.fst

/-- Resource and identity domains survive completed ability resolution whenever
    its structural composition domain is established. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (fresh : InteractionIdentity.Fresh g)
    (budget : InteractionObjectBudget.Budget g) (payloads : ActivatedPayload.Supported g.stack.val)
    (spell : StackSpell) (source : U8) (program : spells.Program)
    (payload : spell.ability = some (source,program))
    (physical : SpellPhysical.Physical g) (nonalloc : SpellNoAllocation.Program program)
    (domain : ActivatedPost.Composition g spell program) :
    Game.resolve_spell g spell ⦃ r => ActivatedInventory.Conserved decks r ∧
      InteractionIdentity.Fresh r ∧ InteractionObjectBudget.Budget r ∧ ActivatedPayload.Supported r.stack.val ∧
      r.priority = g.priority ∧ r.active = g.active ⦄ := by
  rw [ActivatedResolution.dispatch g spell source program payload]
  apply WP.spec_mono (WP.spec_and
    (ActivatedConservation.resolve_preserves decks g inventory spell program source payload physical nonalloc
      domain.targets domain.head domain.next domain.post)
    (ActivatedPost.resolve g spell program source payload domain.targets domain.head domain.next domain.post))
  intro r h
  obtain ⟨after,failed,pruned,executed,cleaned,state⟩ := h.2
  have frame := ActivatedFrames.resolution_frame g after pruned r spell program _ _ failed nonalloc executed cleaned state
  have objects := ActivatedFrames.resolution_objects g after pruned r spell program _ _ failed nonalloc executed cleaned state
  have protocol := ActivatedFrames.resolution_priority g after pruned r spell program _ _ failed executed cleaned state
  exact ⟨h.1,identities g r fresh frame.2.1 objects,allocation decks g r inventory h.1 budget frame,
    by rw [frame.2.2]; exact payloads,protocol⟩

#print axioms resolves
end ActivatedResolutionInvariant
