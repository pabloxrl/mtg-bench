import SpellNoAllocation
import SpellResolutionInventory
import InteractionObjectBudget

open Aeneas Aeneas.Std mtg_engine
namespace SpellAllocation

/-- Drawing changes hand and library separately, but not their combined size. -/
def remaining (s : Seat) := s.hand.length + s.library.length

def Retained (g after : Game) : Prop :=
  ∀ i : Fin 2, remaining after.seats.val[i.val] = remaining g.seats.val[i.val]

theorem damage (g after : Game) (target : Target) (amount : U16)
    (h : SpellDamage.Effect g target amount after) : Retained g after := by
  cases target with
  | Player player =>
    obtain ⟨life,hl,rfl⟩ := h
    intro i
    fin_cases i <;> cases player <;>
      simp [remaining,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
  | Creature id =>
    simp only [SpellDamage.Effect] at h
    split_ifs at h with legal
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := h
      intro i
      fin_cases i <;> simp [remaining,Array.set_val_eq,h0.2.1,h0.2.2.1,h1.2.1,h1.2.2.1]
    · subst after; intro i; rfl

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (h : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed after) :
    Retained g after := by
  obtain ⟨s,hd,rfl⟩ := h
  have count := hd.2.2.2.2.2.2.1.length_eq
  have equal : remaining s = remaining (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)) := by
    simpa [SpellDraw.inventory,remaining,List.length_append] using count
  intro i
  fin_cases i <;> cases hc : spell.controller <;>
    simpa [remaining,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc] using equal

theorem destroy (g after : Game) (id : U8) (h : SpellDestroy.Destroyed g id after) : Retained g after := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  intro i
  fin_cases i <;> simp [remaining,SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq]

theorem modify (g after : Game) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g after change id) : Retained g after := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  intro i
  fin_cases i <;> simp [remaining,SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq]

theorem counters (g after : Game) (id : U8) (amount : U16)
    (h : CounterInstruction.ModifiedGame g after amount id) : Retained g after := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  intro i
  fin_cases i <;> simp [remaining,CounterScan.withBoard,CounterEffect.seatAt,Array.set_val_eq]

theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (h : SpellInstruction.Effect g spell instruction first second failed after) : Retained g after := by
  cases instruction with
  | CreateTokens binding definition quantity =>
    cases binding; cases quantity
    obtain ⟨failed,board,next,rfl,ids,objects⟩ := h
    intro i
    fin_cases i <;> cases player : spell.controller <;>
      simp [remaining,TokenObjects.updated,TokenAllocation.seatAt,TokenAllocation.seatIndex,Array.set_val_eq,player]
  | AddCounters slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SpellInstruction.Effect] at h
      cases target : SpellInstruction.selected spell slot first second with
      | none => simp only [target] at h; rw [h.2]; intro i; rfl
      | some chosen =>
        cases chosen with
        | Player player => simp only [target] at h; rw [h.2]; intro i; rfl
        | Creature id => exact counters g after id amount (by simpa only [target] using h.2)
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SpellInstruction.Effect] at h
      cases ht : SpellInstruction.selected spell slot first second with
      | none => simp only [ht] at h; rw [h.2]; intro i; rfl
      | some target => exact damage g after target amount (by simpa only [ht] using h.2)
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact draw g after spell amount failed h
  | Destroy slot =>
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell slot first second with
    | none => simp only [ht] at h; rw [h.2]; intro i; rfl
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; intro i; rfl
      | Creature id => exact destroy g after id (by simpa only [ht] using h.2)
  | Modify slot change =>
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell slot first second with
    | none => simp only [ht] at h; rw [h.2]; intro i; rfl
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; intro i; rfl
      | Creature id => exact modify g after id change (by simpa only [ht] using h.2)

theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : SpellProgram.Sequenced g after spell program first second failed) :
    Retained g after := by
  obtain ⟨middle,failedHead,head,tail⟩ := h
  have one := instruction g middle spell program.first first second failedHead head
  cases ht : program.second with
  | none => simp only [ht] at tail; rw [tail.1]; exact one
  | some instr =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,he⟩ := tail
    have two := instruction middle after spell instr first second failedNext next
    exact fun i => (two i).trans (one i)

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : SpellProgram.Executed g after spell program first second failed) :
    Retained g after := by
  unfold SpellProgram.Executed at h
  split_ifs at h
  · exact sequenced g after spell program first second failed h
  · rw [h.1]; intro i; rfl

theorem post (g pruned : Game) (spell : StackSpell) (h : SpellPost.Post g spell pruned) :
    Retained g pruned ∧ pruned.next_id = g.next_id ∧ pruned.stack = g.stack := by
  obtain ⟨grave,s0,s1,hgrave,h0,h1,hframe,hcombat⟩ := h
  rw [hframe]
  refine ⟨?_,rfl,rfl⟩
  intro i
  fin_cases i <;> cases hc : spell.controller
  all_goals
    simp only [SpellPost.cleared,Array.set_val_eq,List.getElem_set]
    simp [remaining,h0.2.1,h0.2.2.1,h1.2.1,h1.2.2.1,
      SpellPost.seated,hc,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]

theorem finish (g : Game) (controller : Player) (failed : Bool) :
    Retained g (SpellProgram.finish g controller failed) ∧
      (SpellProgram.finish g controller failed).next_id = g.next_id ∧
      (SpellProgram.finish g controller failed).stack = g.stack := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨fun _ => rfl,rfl,rfl⟩

theorem resolution (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (he : SpellProgram.Executed g after spell program first second failed)
    (domain : SpellNoAllocation.Program program)
    (hp : SpellPost.Post after spell pruned) (hr : r = SpellProgram.finish pruned spell.controller failed) :
    Retained g r ∧ r.next_id = g.next_id ∧ r.stack = g.stack := by
  have one := executed g after spell program first second failed he
  have frame := (SpellConservation.executed g after spell program first second failed he).1
  have nextId := SpellNoAllocation.executed g after spell program first second failed domain he
  have stackEq : after.stack = g.stack := by rw [frame]
  have two := post after pruned spell hp
  rw [hr]
  have three := finish pruned spell.controller failed
  exact ⟨fun i => (three.1 i).trans ((two.1 i).trans (one i)),
    three.2.1.trans (two.2.1.trans nextId),
    three.2.2.trans (two.2.2.trans stackEq)⟩

/-- Each resolved spell moves exactly one physical card into board/grave
    usage; drawing preserves the hand+library term of the conservation law. -/
theorem used_resolution (decks : Player → cards.Deck) (g r : Game)
    (h : InteractionInventory.Conserved decks g) (conserved : InteractionInventory.Conserved decks r)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (hstack : g.stack.val = rest.val ++ [spell])
    (frame : Retained (InteractionStack.popped g rest) r ∧
      r.next_id = g.next_id ∧ r.stack = rest) :
    InteractionObjectBudget.used r = InteractionObjectBudget.used g + 1 := by
  have old0 := InteractionInventory.seat_total decks g h .One
  have old1 := InteractionInventory.seat_total decks g h .Two
  have new0 := InteractionInventory.seat_total decks r conserved .One
  have new1 := InteractionInventory.seat_total decks r conserved .Two
  have partitionOld := InteractionInventory.stack_partition g.stack.val
  have partitionNew := InteractionInventory.stack_partition r.stack.val
  have rem0 := frame.1 0
  have rem1 := frame.1 1
  have stack := frame.2.2
  have stacklen := congrArg List.length hstack
  simp [remaining,InteractionStack.popped] at rem0 rem1
  simp [TwoDeck.atPlayer,TwoDeck.player] at old0 old1 new0 new1
  simp only [List.length_append,List.length_singleton] at stacklen
  have restlen := congrArg alloc.vec.Vec.length stack
  change r.seats.val[0].board.length + r.seats.val[0].graveyard.length +
      r.seats.val[1].board.length + r.seats.val[1].graveyard.length =
    g.seats.val[0].board.length + g.seats.val[0].graveyard.length +
      g.seats.val[1].board.length + g.seats.val[1].graveyard.length + 1
  simp only [alloc.vec.Vec.length] at *
  omega

/-- The used-card budget survives draws, destruction and temporary effects.
    Draws preserve hand+library, so they cannot replenish the allocation budget. -/
@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (h : InteractionInventory.Conserved decks g) (budget : InteractionObjectBudget.Budget g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hstack : g.stack.val = rest.val ++ [spell]) (program : spells.Program)
    (hab : (Mana.facts spell.card).ability = .Spell program)
    (nonalloc : SpellNoAllocation.Program program) (physical : SpellPhysical.Physical g)
    (domain : SpellPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => InteractionObjectBudget.Budget r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [hstack]; simp
  have hc := InteractionInventory.stack_supported decks g h spell mem
  have inv := SpellResolutionInventory.preserves decks g h rest spell ordinary hstack program hab nonalloc physical domain
  rw [SpellProgram.dispatch_expanded _ spell program ordinary hc hab] at inv ⊢
  apply WP.spec_mono (WP.spec_and inv
    (SpellPost.resolve _ spell program ordinary domain.targets domain.head domain.next domain.post))
  rintro r ⟨conserved,after,failed,pruned,he,hp,hr⟩
  have frame := resolution (InteractionStack.popped g rest) after pruned r spell program _ _ failed he nonalloc hp hr
  have old0 := InteractionInventory.seat_total decks g h .One
  have old1 := InteractionInventory.seat_total decks g h .Two
  have new0 := InteractionInventory.seat_total decks r conserved .One
  have new1 := InteractionInventory.seat_total decks r conserved .Two
  have partitionOld := InteractionInventory.stack_partition g.stack.val
  have partitionNew := InteractionInventory.stack_partition r.stack.val
  have rem0 := frame.1 0
  have rem1 := frame.1 1
  have next := frame.2.1
  have stack := frame.2.2
  have stacklen := congrArg List.length hstack
  simp [remaining,InteractionStack.popped] at rem0 rem1 next stack
  simp [TwoDeck.atPlayer,TwoDeck.player] at old0 old1 new0 new1
  simp only [List.length_append,List.length_singleton] at stacklen
  have restlen := congrArg alloc.vec.Vec.length stack
  simp only [InteractionObjectBudget.Budget,InteractionObjectBudget.used] at budget ⊢
  change g.next_id.val ≤ g.seats.val[0].board.length + g.seats.val[0].graveyard.length +
    g.seats.val[1].board.length + g.seats.val[1].graveyard.length at budget
  change r.next_id.val ≤ r.seats.val[0].board.length + r.seats.val[0].graveyard.length +
    r.seats.val[1].board.length + r.seats.val[1].graveyard.length
  rw [next]
  simp only [alloc.vec.Vec.length] at *
  omega

#print axioms preserves
#print axioms executed
end SpellAllocation
