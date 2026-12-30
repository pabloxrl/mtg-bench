import SpellDomain
import ActivatedPost
import ActivatedRegistry
import ActivatedBudget

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDomain

structure Boundary (g : Game) : Prop where
  zones : ∀ i : Fin 2, g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
    g.seats.val[i.val].graveyard.length + g.seats.val[i.val].board.length ≤ 40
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

theorem targets (g : Game) (spell : StackSpell) (h : Boundary g) : SpellTargets.Ready g := by
  refine ⟨?_,?_,?_⟩
  · intro i; have z := h.zones i; change g.seats.val[i.val].board.length ≤ 40; omega
  · exact h.cards
  · exact unique g h.identities

theorem selected_temporary (limit : Int) (g after : Game) (spell : StackSpell)
    (program : spells.Program) (first second failed : Bool)
    (selected : ActivatedRegistry.SelectedProgram program)
    (executed : SpellProgram.Executed g after spell program first second failed)
    (bounded : SpellTemporaryBounds.Bounded limit g) : SpellTemporaryBounds.Bounded limit after := by
  unfold SpellProgram.Executed at executed
  split_ifs at executed
  · obtain ⟨middle,failedHead,head,tail⟩ := executed
    simp only [selected.1] at tail
    rw [tail.1]
    rcases selected.2 with damage | draw
    · rw [damage.2] at head
      change failedHead = false ∧ _ at head
      have effect := head.2
      cases choice : SpellInstruction.selected spell .First first second with
      | none =>
        simp only [choice] at effect
        rw [effect]; exact bounded
      | some target =>
        simp only [choice] at effect
        exact SpellTemporaryBounds.damage limit g middle target 1#u16 effect bounded
    · rw [draw.2] at head
      exact SpellTemporaryBounds.draw limit g middle spell 1#u16 failedHead head bounded
  · rw [executed.1]; exact bounded

theorem post (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : Boundary g)
    (shape : program.second = none) (nonalloc : SpellNoAllocation.Program program)
    (noCounters : SpellCounterBound.Program program) (temporaryPreserved : SpellTemporaryBounds.Bounded 320 after)
    (he : SpellProgram.Executed g after spell program first second failed) : ActivatedPost.Ready after := by
  have conserved := SpellConservation.executed g after spell program first second failed he
  have objects := SpellObjects.executed g after spell program first second failed nonalloc he
  have nextId := SpellNoAllocation.executed g after spell program first second failed nonalloc he
  have counterBounds := SpellCounterBound.preserved 320 g after spell program first second failed noCounters h.counters he
  have ids : (InteractionIdentity.ids after).Sublist (InteractionIdentity.ids g) := by
    have sub := ((objects 0).append (objects 1)).map Prod.fst
    simpa [InteractionIdentity.ids,SpellObjects.key,List.map_append,List.map_map,Function.comp_def] using sub
  have fresh := InteractionIdentity.retained g after h.identities nextId ids
  have temp := temporaryPreserved
  refine ⟨?_,?_,?_⟩
  · intro i
    have bounds := SpellObjectCount.zone_bounds g after spell program first second failed nonalloc he i (h.zones i)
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
  · have eq : after.combat = g.combat := by rw [conserved.1]
    rw [eq]; exact h.combat
  · have eq : after.combat = g.combat := by rw [conserved.1]
    rw [eq]; exact h.blockers


/-- The selected damage/draw catalog discharges continuation and post-effect
    domains from structural state bounds and a one-point damage margin. -/
theorem composition (g : Game) (spell : StackSpell) (program : spells.Program)
    (h : Boundary g) (selected : ActivatedRegistry.SelectedProgram program)
    (damageRoom : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.damage.val + 1 ≤ 65535) :
    ActivatedPost.Composition g spell program := by
  refine ⟨targets g spell h,?_,?_,?_⟩
  · rcases selected.2 with damage | draw
    · rw [damage.2]
      exact ⟨targets g spell h,damageRoom⟩
    · rw [draw.2]
      exact SpellRegistry.ready g spell _ (by simp [SpellRegistry.SupportedInstruction]) h.zones h.temporary h.cards
  · intro middle failed head instruction eq
    rw [selected.1] at eq
    contradiction
  · intro after failed executed
    exact post g after spell program _ _ failed h selected.1 (ActivatedRegistry.no_allocation program selected) (ActivatedRegistry.no_counters program selected)
      (selected_temporary 320 g after spell program _ _ failed selected executed h.temporary) executed

theorem popped (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g)
    (allocation : InteractionObjectBudget.Budget g) (fresh : InteractionIdentity.Fresh g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell])
    (temp : SpellTemporaryBounds.Bounded 320 g)
    (counterBound : SpellCounterBound.Bounded 320 g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Boundary (InteractionStack.popped g rest) := by
  have mem : spell ∈ g.stack.val := by rw [stack]; simp
  refine ⟨?_,cards,⟨fresh.below,fresh.unique⟩,ActivatedBudget.capacity decks g inventory allocation,temp,counterBound,combat,blockers⟩
  · intro i
    have one := ActivatedInventory.seat_total decks g inventory .One
    have two := ActivatedInventory.seat_total decks g inventory .Two
    fin_cases i <;> simp [InteractionStack.popped,TwoDeck.atPlayer,TwoDeck.player] at one two ⊢ <;> omega

#print axioms popped
#print axioms selected_temporary
#print axioms composition
#print axioms post
end ActivatedDomain
