import InteractionIdentity
import SpellTemporaryBounds
import SpellObjectCount
import SpellCounterBound

open Aeneas Aeneas.Std mtg_engine
namespace SpellDomain

/-- Structural inputs at a popped spell boundary. The forty-card reservation
    leaves room for that spell's later graveyard movement. -/
structure Boundary (g : Game) (spell : StackSpell) : Prop where
  zones : ∀ i : Fin 2, g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
    g.seats.val[i.val].graveyard.length + g.seats.val[i.val].board.length ≤ 40
  reserved : let s := TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)
    s.hand.length + s.library.length + s.graveyard.length + s.board.length < 40
  cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52
  identities : InteractionIdentity.Fresh g
  capacity : g.next_id.val ≤ 80
  temporary : SpellTemporaryBounds.Bounded 320 g
  counters : SpellCounterBound.Bounded 320 g
  combat : g.combat.length ≤ 40
  blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40

theorem unique (g : Game) (h : InteractionIdentity.Fresh g) (i : Fin 2) :
    ∀ p ∈ g.seats.val[i.val].board.val, ∀ q ∈ g.seats.val[i.val].board.val, p.id = q.id → p = q := by
  fin_cases i
  · exact InteractionIdentity.board_unique g h .One
  · exact InteractionIdentity.board_unique g h .Two

theorem targets (g : Game) (spell : StackSpell) (h : Boundary g spell) : SpellTargets.Ready g := by
  refine ⟨?_,?_,?_⟩
  · intro i; have z := h.zones i; change g.seats.val[i.val].board.length ≤ 40; omega
  · exact h.cards
  · exact unique g h.identities

theorem temporary (limit : Int) (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (shape : program.second = none)
    (supported : SpellRegistry.SupportedInstruction program.first)
    (h : SpellProgram.Executed g after spell program first second failed)
    (bound : SpellTemporaryBounds.Bounded limit g) : SpellTemporaryBounds.Bounded (limit + 4) after := by
  unfold SpellProgram.Executed at h
  split_ifs at h
  · obtain ⟨middle,failedHead,head,tail⟩ := h
    simp only [shape] at tail
    rw [tail.1]
    exact SpellTemporaryBounds.instruction limit g middle spell program.first first second failedHead supported head bound
  · rw [h.1]; exact SpellTemporaryBounds.weaken limit g bound

/-- All postprocessing domains are preserved by the actual selected effects.
    Card and object bounds come from inventory/key conservation; arithmetic
    comes from the checked catalog's nonnegative changes of at most four. -/
theorem post (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : Boundary g spell)
    (shape : program.second = none) (supported : SpellRegistry.SupportedInstruction program.first)
    (he : SpellProgram.Executed g after spell program first second failed) : SpellPost.Ready after spell := by
  have noalloc : SpellNoAllocation.Program program :=
    ⟨SpellNoAllocation.supported _ supported,by intro instruction present; simp [shape] at present⟩
  have nochanges : SpellCounterBound.Program program :=
    ⟨SpellCounterBound.supported _ supported,by intro instruction present; simp [shape] at present⟩
  have counterBounds := SpellCounterBound.preserved 320 g after spell program first second failed nochanges h.counters he
  have conserved := SpellConservation.executed g after spell program first second failed he
  have objects := SpellObjects.executed g after spell program first second failed noalloc he
  have nextId := SpellNoAllocation.executed g after spell program first second failed noalloc he
  have ids : (InteractionIdentity.ids after).Sublist (InteractionIdentity.ids g) := by
    have sub := ((objects 0).append (objects 1)).map Prod.fst
    simpa [InteractionIdentity.ids,SpellObjects.key,List.map_append,List.map_map,Function.comp_def] using sub
  have fresh := InteractionIdentity.retained g after h.identities nextId ids
  have temp := temporary 320 g after spell program first second failed shape supported he h.temporary
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have bounds := SpellObjectCount.zone_bounds g after spell program first second failed noalloc he i (h.zones i)
    have cards : ∀ p ∈ after.seats.val[i.val].board.val, p.card.val < 52 := by
      intro p hp
      have mem := (objects i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩)
      obtain ⟨old,hold,key⟩ := List.mem_map.mp mem
      have same := congrArg Prod.snd key
      have hc := h.cards i old hold
      simp only [SpellObjects.key] at same
      omega
    refine ⟨bounds.2.2,bounds.2.1,cards,?_,?_,unique after fresh i⟩
    · intro p hp
      have mem : p.id.val ∈ InteractionIdentity.ids after := by
        fin_cases i <;> simp [InteractionIdentity.ids,List.mem_map] <;> aesop
      have hb := fresh.below p.id.val mem
      rw [nextId] at hb
      have cap := h.capacity
      omega
    · intro p hp
      have base := SpellRegistry.base_toughness p.card (cards p hp)
      have printed : (PermanentToughness.printed p).val ≤ 7 := by
        cases token : p.token <;> simp [PermanentToughness.printed,token] <;> exact base
      have counter := counterBounds i p hp
      have t := temp i p hp
      simp only [SpellTemporaryBounds.Stats] at t
      refine ⟨by omega,by omega,by omega,?_⟩
      simp only [PermanentToughness.effective]
      omega
  · cases hc : spell.controller
    · have reserve := h.reserved
      simp [TwoDeck.atPlayer,TwoDeck.player,hc] at reserve ⊢
      have total := SpellObjectCount.zone_total_le g after spell program first second failed noalloc he 0
      simp [alloc.vec.Vec.length] at total
      omega
    · have reserve := h.reserved
      simp [TwoDeck.atPlayer,TwoDeck.player,hc] at reserve ⊢
      have total := SpellObjectCount.zone_total_le g after spell program first second failed noalloc he 1
      simp [alloc.vec.Vec.length] at total
      omega
  · have eq : after.combat = g.combat := by rw [conserved.1]
    rw [eq]; exact h.combat
  · have eq : after.combat = g.combat := by rw [conserved.1]
    rw [eq]; exact h.blockers

/-- The selected catalog discharges next-instruction and post-effect premises
    from concrete state conditions, not assumed successful helper results. -/
theorem composition (g : Game) (spell : StackSpell) (program : spells.Program)
    (hc : spell.card.val < 52) (hab : (Mana.facts spell.card).ability = .Spell program)
    (h : Boundary g spell) : SpellPost.Composition g spell program := by
  have shape := SpellRegistry.program_shape spell.card hc program hab
  refine ⟨targets g spell h,?_,?_,?_⟩
  · exact SpellRegistry.ready g spell program.first shape.2 h.zones h.temporary h.cards
  · intro middle failed head instruction eq
    rw [shape.1] at eq
    contradiction
  · intro after failed he
    exact post g after spell program _ _ failed h shape.1 shape.2 he

/-- Popping a conserved physical card establishes every structural reservation
    from the existing allocation and identity invariants. Temporary-stat and
    combat bounds are the remaining whole-game arithmetic obligations. -/
theorem popped (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g)
    (allocation : InteractionObjectBudget.Budget g) (fresh : InteractionIdentity.Fresh g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell])
    (temp : SpellTemporaryBounds.Bounded 320 g)
    (counterBound : SpellCounterBound.Bounded 320 g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Boundary (InteractionStack.popped g rest) spell := by
  have mem : spell ∈ g.stack.val := by rw [stack]; simp
  refine ⟨?_,?_,cards,⟨fresh.below,fresh.unique⟩,InteractionObjectBudget.capacity decks g inventory allocation,temp,counterBound,combat,blockers⟩
  · intro i
    have one := InteractionInventory.seat_total decks g inventory .One
    have two := InteractionInventory.seat_total decks g inventory .Two
    fin_cases i <;> simp [InteractionStack.popped,TwoDeck.atPlayer,TwoDeck.player] at one two ⊢ <;> omega
  · have total := InteractionInventory.seat_total decks g inventory spell.controller
    have positive := List.length_pos_of_mem (InteractionInventory.stack_card_mem g spell mem)
    simp only [InteractionStack.popped]
    omega

/-- Actual selected program composition without semantic-preservation premises. -/
theorem popped_composition (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g)
    (allocation : InteractionObjectBudget.Budget g) (fresh : InteractionIdentity.Fresh g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell])
    (temp : SpellTemporaryBounds.Bounded 320 g)
    (counterBound : SpellCounterBound.Bounded 320 g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (program : spells.Program) (legacy : spell.card.val < 52) (hab : (Mana.facts spell.card).ability = .Spell program) :
    SpellPost.Composition (InteractionStack.popped g rest) spell program := by
  have mem : spell ∈ g.stack.val := by rw [stack]; simp
  exact composition _ spell program legacy hab
    (popped decks g inventory allocation fresh rest spell stack temp counterBound cards combat blockers)

#print axioms popped_composition
#print axioms composition
end SpellDomain
