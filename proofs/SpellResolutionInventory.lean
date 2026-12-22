import SpellPost
import InteractionInventoryResolution

open Aeneas Aeneas.Std mtg_engine
namespace SpellResolutionInventory
open OpeningTransition OpeningActions InteractionInventory InteractionInventoryResolution SpellPost

/-- Effects conserve each player's zones and stack, including drawing. -/
theorem effects (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : SpellProgram.Executed g after spell program first second failed) :
    ∀ p, (inventory after p).Perm (inventory g p) := by
  have conserved := SpellConservation.executed g after spell program first second failed h
  have stack := congrArg Game.stack conserved.1
  apply seats_conserve g after stack
  intro p
  cases p
  · simpa [TwoDeck.atPlayer,TwoDeck.player,seatCards,SpellDestroy.seatInventory] using conserved.2 0
  · simpa [TwoDeck.atPlayer,TwoDeck.player,seatCards,SpellDestroy.seatInventory] using conserved.2 1

/-- Lethal removal partitions the existing board, including temporary toughness. -/
theorem removed (s r : Seat) (h : Removed s r) : (seatCards r).Perm (seatCards s) := by
  simp only [seatCards,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  have partition := List.perm_append_comm.trans (SpellStateBased.partition (Array.repeat 80#usize false) s.board.val)
  simpa only [List.append_assoc] using partition.append_left (s.hand.val ++ s.library.val ++ s.graveyard.val)

/-- Cleanup moves the resolving spell into its controller's graveyard exactly
    once; lethal removal and combat pruning create or lose no physical cards. -/
theorem post (g pruned : Game) (spell : StackSpell) (h : Post g spell pruned) :
    ∀ p, (inventory pruned p).Perm (inventory g p ++ if spell.controller = p then [spell.card] else []) := by
  obtain ⟨grave,s0,s1,hgrave,h0,h1,hframe,hcombat⟩ := h
  let added : Game := {g with seats := seated g spell grave}
  have p0 := removed _ _ h0
  have p1 := removed _ _ h1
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
    (hp : Post after spell pruned) (hr : r = SpellProgram.finish pruned spell.controller failed) :
    ∀ p, (inventory r p).Perm (inventory g p ++ if spell.controller = p then [spell.card] else []) := by
  intro p
  rw [hr,finish]
  exact (post after pruned spell hp p).trans ((effects g after spell program first second failed he p).append_right _)

/-- Complete program resolution preserves the forty-card inventory after
    popping exactly the top stack object. -/
@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hstack : g.stack.val = rest.val ++ [spell]) (program : spells.Program)
    (hab : (Mana.facts spell.card).ability = .Spell program)
    (domain : Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Conserved decks r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [hstack]; simp
  have hc := stack_supported decks g h spell mem
  rw [SpellProgram.dispatch _ spell program ordinary hc hab]
  apply WP.spec_mono (SpellPost.resolve _ spell program ordinary domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,he,hp,hr⟩ p
  have perm := resolution (InteractionStack.popped g rest) after pruned r spell program _ _ failed he hp hr p
  have popped : inventory (InteractionStack.popped g rest) p ++
      (if spell.controller = p then [spell.card] else []) = inventory g p := by
    by_cases same : spell.controller = p <;>
      simp [inventory,stackCards,InteractionStack.popped,hstack,List.filter_append,List.map_append,List.append_assoc,same]
  rw [popped] at perm
  exact perm.trans (h p)

#print axioms preserves
#print axioms resolution
end SpellResolutionInventory
