import ActivatedOrdinaryInvariant

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCreature
open OpeningTransition ActivatedInventory
open InteractionInventory (seatCards)
open InteractionInventoryResolution (insert_before_tail)

theorem creature_move (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (hstack : g.stack.val = rest.val ++ [spell]) (ordinary : spell.ability = none)
    (board : alloc.vec.Vec Permanent) (next : U8)
    (hboard : board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val ++
      [⟨g.next_id, spell.card, none, false, true, 0#u16, 0#u16, spells.Temporary.NONE⟩]) (p : Player) :
    (inventory {InteractionStack.popped g rest with seats := g.seats.set (actorIndex spell.controller) {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board := board}, next_id := next} p).Perm (inventory g p) := by
  have moved := insert_before_tail (seatCards (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)))
    (stackCards rest.val spell.controller) spell.card
  cases hc : spell.controller <;> cases p
  all_goals
    simp [inventory, seatCards, stackCards, InteractionStack.popped, hstack, hboard, ordinary, hc,
      actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.append_assoc] at moved ⊢
  all_goals exact moved


theorem potential (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell])
    (board : alloc.vec.Vec Permanent) (next : U8)
    (objects : board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val ++
      [⟨g.next_id,spell.card,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩])
    (budget : ActivatedPotential.Budget g) :
    ActivatedPotential.Budget {InteractionStack.popped g rest with
      seats := g.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board},next_id := next} := by
  have count := congrArg List.length stack
  simp only [List.length_append,List.length_cons,List.length_nil] at count
  cases controller : spell.controller <;>
    simp [ActivatedPotential.Budget,ActivatedPotential.potential,ActivatedPotential.unspent,
      actorIndex,controller,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,InteractionStack.popped,
      alloc.vec.Vec.length,objects,ActivatedPotential.credit] at budget count ⊢
  all_goals omega

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (damage : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      ActivatedInvariant.Domain decks (ActivatedClosedStack.closed r) ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
  have capacity := ActivatedOrdinaryBoundary.fresh_slot decks g spell domain.structural.inventory domain.structural.allocation member ordinary
  have total := ActivatedInventory.seat_total decks g domain.structural.inventory spell.controller
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
  apply WP.spec_mono (InteractionResolution.creature_resolves (InteractionStack.popped g rest) spell ordinary registered damage program
    (by simpa only [InteractionStack.popped] using
      (show (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max by omega))
    (by simpa only [InteractionStack.popped] using (show g.next_id.val < 255 by omega)))
  rintro r ⟨board,next,nextId,objects,state⟩
  change next.val = g.next_id.val + 1 at nextId
  rw [state]
  have inventory : Conserved decks {InteractionStack.popped g rest with
      seats := g.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board},next_id := next} := by
    intro player
    exact (creature_move g rest spell stack ordinary board next objects player).trans (domain.structural.inventory player)
  have identity := InteractionIdentity.allocated (InteractionStack.popped g rest) _
    ⟨domain.structural.identities.below,domain.structural.identities.unique⟩
    (InteractionIdentity.appended (InteractionStack.popped g rest) spell.controller board spell.card next objects) nextId
  have resource := SpellResourceAllocation.allocated (InteractionStack.popped g rest) spell.controller
    {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board}
    ⟨g.next_id,spell.card,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩
    ⟨domain.resource.nonnegative,domain.resource.power,domain.resource.toughness⟩ rfl objects rfl
  refine ⟨⟨inventory,⟨identity.below,identity.unique⟩,?_,?_,⟨?_,?_⟩,?_,domain.structural.legacy⟩,?_,
    potential g rest spell stack board next objects domain.potential,
    ⟨resource.nonnegative,resource.power,resource.toughness⟩,?_⟩
  · have old := domain.structural.allocation
    have count := congrArg List.length objects
    simp only [List.length_append,List.length_cons,List.length_nil] at count
    cases controller : spell.controller <;>
      simp [InteractionObjectBudget.Budget,InteractionObjectBudget.used,ActivatedClosedStack.closed,
        InteractionStack.popped,actorIndex,controller,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
        alloc.vec.Vec.length] at old count ⊢
    all_goals omega
  · exact ActivatedPayload.popped rest.val spell (stack ▸ domain.structural.payload)
  · exact domain.structural.protocol.active
  · intro _
    exact domain.structural.protocol.active
  · exact domain.structural.triggers_empty
  · have here : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val,
        ActivatedBoardFrames.Bounds p := by
      cases controller : spell.controller <;> simpa [TwoDeck.atPlayer,TwoDeck.player,actorFin,actorIndex,controller] using domain.bounds (OpeningTransition.actorFin spell.controller)
    have new : ∀ p ∈ board.val, ActivatedBoardFrames.Bounds p := by
      intro p hp
      rw [objects] at hp
      rcases List.mem_append.mp hp with old | new
      · exact here p old
      · simp only [List.mem_singleton] at new
        rw [new]
        simp [ActivatedBoardFrames.Bounds,SpellTemporaryBounds.Stats,spells.Temporary.NONE]
    intro i
    fin_cases i <;> cases controller : spell.controller <;>
      simp [ActivatedClosedStack.closed,InteractionStack.popped,actorIndex,controller,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
    all_goals first | exact new | exact domain.bounds 0 | exact domain.bounds 1
  · have here : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val,
        p.token = none ∧ p.plus_one_counters.val ≤ 0 := by
      cases controller : spell.controller <;>
        simpa [TwoDeck.atPlayer,TwoDeck.player,actorFin,actorIndex,controller] using
          (fun p hp => And.intro (domain.plain.1 (actorFin spell.controller) p hp)
            (domain.plain.2 (actorFin spell.controller) p hp))
    have new : ∀ p ∈ board.val, p.token = none ∧ p.plus_one_counters.val ≤ 0 := by
      intro p hp
      rw [objects] at hp
      rcases List.mem_append.mp hp with old | added
      · exact here p old
      · simp only [List.mem_singleton] at added
        rw [added]
        exact ⟨rfl,by simp⟩
    have all : ∀ i : Fin 2, ∀ p ∈
        ({InteractionStack.popped g rest with seats := (g.seats.set (actorIndex spell.controller)
          {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board}), next_id := next} : Game).seats.val[i.val].board.val,
        p.token = none ∧ p.plus_one_counters.val ≤ 0 := by
      intro i
      fin_cases i <;> cases controller : spell.controller <;>
        simp [InteractionStack.popped,actorIndex,controller,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
      all_goals first
        | simpa using new
        | simpa using (fun p hp => And.intro (domain.plain.1 0 p hp) (domain.plain.2 0 p hp))
        | simpa using (fun p hp => And.intro (domain.plain.1 1 p hp) (domain.plain.2 1 p hp))
    exact ⟨fun i p hp => (all i p hp).1,fun i p hp => (all i p hp).2⟩

#print axioms creature_move
#print axioms potential
#print axioms resolves
end ActivatedCreature
