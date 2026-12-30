import ActivatedOrdinaryBoundary
import SpellPost

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedSpellConservation
open OpeningTransition OpeningActions ActivatedInventory SpellPost
open InteractionInventory (seatCards)
open InteractionInventoryResolution (insert_before_tail)
open ActivatedConservation (seats_conserve effects removed)

theorem post (g pruned : Game) (spell : StackSpell) (physical : SpellPhysical.Physical g) (h : Post g spell pruned) :
    ∀ p, (inventory pruned p).Perm (inventory g p ++ if spell.controller = p then [spell.card] else []) := by
  obtain ⟨grave,s0,s1,hgrave,h0,h1,hframe,hcombat⟩ := h
  let added : Game := {g with seats := seated g spell grave}
  have unchanged : ∀ i : Fin 2, (seated g spell grave).val[i.val].board = g.seats.val[i.val].board := by
    intro i
    fin_cases i <;> cases player : spell.controller <;>
      simp [seated,TwoDeck.atPlayer,TwoDeck.player,actorIndex,Array.set_val_eq,player]
  have seatedPhysical : ∀ i : Fin 2, ∀ p ∈ (seated g spell grave).val[i.val].board.val, p.token = none := by
    intro i
    rw [unchanged i]
    exact physical i
  have p0 := removed _ _ (seatedPhysical 0) h0
  have p1 := removed _ _ (seatedPhysical 1) h1
  have conserved : ∀ p, (inventory (cleared g spell grave s0 s1) p).Perm (inventory added p) := by
    apply seats_conserve added (cleared g spell grave s0 s1) rfl
    intro p
    cases p
    · simpa [cleared,added,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using p0
    · simpa [cleared,added,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using p1
  have moved : ∀ p, (inventory added p).Perm (inventory g p ++ if spell.controller = p then [spell.card] else []) := by
    intro p
    let seat := TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)
    have hp := insert_before_tail (seat.hand.val ++ seat.library.val ++ seat.graveyard.val)
      (seat.board.val.map Permanent.card ++ stackCards g.stack.val p) spell.card
    cases hc : spell.controller <;> cases p
    all_goals
      simp [inventory,seatCards,added,seated,seat,hc,hgrave,actorIndex,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.append_assoc] at hp ⊢
    all_goals exact hp
  intro p
  rw [hframe]
  exact (conserved p).trans (moved p)

/-- Terminal outcomes change neither zones nor stack inventory. -/
theorem finish (g : Game) (controller : Player) (failed : Bool) (p : Player) :
    inventory (SpellProgram.finish g controller failed) p = inventory g p := by
  simp only [SpellProgram.finish]
  split_ifs <;> rfl

/-- Inventory conservation for the complete semantic resolver result. -/
theorem resolution (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (he : SpellProgram.Executed g after spell program first second failed)
    (physical : SpellPhysical.Physical g) (nonalloc : SpellNoAllocation.Program program)
    (hp : Post after spell pruned) (hr : r = SpellProgram.finish pruned spell.controller failed) :
    ∀ p, (inventory r p).Perm (inventory g p ++ if spell.controller = p then [spell.card] else []) := by
  intro p
  rw [hr,finish]
  exact (post after pruned spell (SpellPhysical.preserved g after spell program first second failed nonalloc physical he) hp p).trans ((effects g after spell program first second failed physical nonalloc he p).append_right _)

/-- Complete program resolution preserves the forty-card inventory after
    popping exactly the top stack object. -/
@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hstack : g.stack.val = rest.val ++ [spell]) (program : spells.Program)
    (hab : (Mana.facts spell.card).ability = .Spell program)
    (physical : SpellPhysical.Physical g) (legacy : LegacyRegistry.Decks decks)
    (domain : Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Conserved decks r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [hstack]; simp
  have hc := ActivatedOrdinaryBoundary.registered decks g spell h mem ordinary legacy
  rw [SpellProgram.dispatch _ spell program ordinary hc hab]
  apply WP.spec_mono (SpellPost.resolve _ spell program ordinary domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,he,hp,hr⟩ p
  have perm := resolution (InteractionStack.popped g rest) after pruned r spell program _ _ failed he physical (SpellNoAllocation.ordinary spell.card hc program hab) hp hr p
  have popped : inventory (InteractionStack.popped g rest) p ++
      (if spell.controller = p then [spell.card] else []) = inventory g p := by
    by_cases same : spell.controller = p <;>
      simp [inventory,stackCards,InteractionStack.popped,hstack,List.filter_append,List.map_append,List.append_assoc,same,ordinary]
  rw [popped] at perm
  exact perm.trans (h p)

#print axioms post
#print axioms resolution
#print axioms preserves
end ActivatedSpellConservation
