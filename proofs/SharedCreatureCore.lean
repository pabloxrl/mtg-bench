import SharedObjectCore
import SharedRecipeCreature
import EventCreditCreature
import SpellResourceAllocation
import SharedRecipeReadiness

open Aeneas Aeneas.Std mtg_engine
namespace SharedCreatureCore
open OpeningTransition ActivatedInventory
open InteractionInventoryResolution (insert_before_tail)

theorem creature_move (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (hstack : g.stack.val = rest.val ++ [spell]) (ordinary : spell.ability = none)
    (board : alloc.vec.Vec Permanent) (next : U8)
    (hboard : board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val ++
      [⟨g.next_id, spell.card, none, false, true, 0#u16, 0#u16, spells.Temporary.NONE⟩]) (p : Player) :
    (SharedInventory.inventory {InteractionStack.popped g rest with seats := g.seats.set (actorIndex spell.controller) {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board := board}, next_id := next} p).Perm (SharedInventory.inventory g p) := by
  have moved := insert_before_tail (SpellDestroy.seatInventory (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)))
    (stackCards rest.val spell.controller) spell.card
  cases hc : spell.controller <;> cases p
  all_goals
    simp [SharedInventory.inventory, SpellDestroy.seatInventory, stackCards, InteractionStack.popped, hstack, hboard, ordinary, hc,
      actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.append_assoc] at moved ⊢
  all_goals exact moved


set_option maxHeartbeats 600000 in
/-- Actual physical creature resolution consumes its stack credit, allocates a
fresh object and captures the ETB program under its controller. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (before : SharedObjectCore.Core decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (damage : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p)
    (boardRoom : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max)
    (pendingRoom : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedObjectCore.Core decks r ⦄ := by
  have registered := (before.payloads spell (by rw [stack]; simp)).1
  have identityRoom : g.next_id.val < 255 := by have := before.recipe.1; omega
  have reservation :
      (InteractionStack.popped g rest).next_id.val + TokenCapacity.remaining (InteractionStack.popped g rest) + TokenCapacity.stack spell ≤ 120 ∧
      CounterCapacity.used (InteractionStack.popped g rest) + CounterCapacity.remaining (InteractionStack.popped g rest) + CounterCapacity.stack spell ≤ 16 := by
    have bound := before.recipe
    simp only [SharedRecipeResources.Budget,InteractionStack.popped,TokenCapacity.remaining,
      CounterCapacity.remaining,CounterCapacity.used,stack,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at bound ⊢
    omega
  have eventReservation : EventCapacity.remaining (InteractionStack.popped g rest) + EventCapacity.stack spell ≤ 80 := by
    have bound := before.events
    simp only [EventCapacity.Budget,EventCapacity.remaining,InteractionStack.popped,stack,
      List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at bound ⊢
    omega
  apply WP.spec_mono (WP.spec_and
    (InteractionResolution.creature_resolves_expanded (InteractionStack.popped g rest) spell ordinary registered damage program boardRoom identityRoom pendingRoom)
    (WP.spec_and
      (SharedRecipeCreature.resolves (InteractionStack.popped g rest) spell reservation.1 reservation.2 ordinary registered damage program boardRoom pendingRoom)
      (EventCreditCreature.resolves (InteractionStack.popped g rest) spell eventReservation ordinary registered damage program boardRoom identityRoom pendingRoom)))
  rintro r ⟨⟨board,next,batch,nextId,objects,pending,active,state⟩,recipe,events⟩
  have inventory : SharedInventory.Conserved decks r := by
    intro player
    rw [state]
    exact (creature_move g rest spell stack ordinary board next objects player).trans (before.inventory player)
  have fresh := InteractionIdentity.allocated (InteractionStack.popped g rest) _
    ⟨before.resources.1.below,before.resources.1.unique⟩
    (InteractionIdentity.appended (InteractionStack.popped g rest) spell.controller board spell.card next objects) nextId
  have temporary := SpellResourceAllocation.allocated (InteractionStack.popped g rest) spell.controller
    {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board}
    ⟨g.next_id,spell.card,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩
    ⟨before.temporary.nonnegative,before.temporary.power,before.temporary.toughness⟩ rfl objects rfl
  have here : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val,
      p.card.val < 60 ∧ TokenOriginFrames.key p = true := by
    cases controller : spell.controller <;>
      simp [TwoDeck.atPlayer,TwoDeck.player,controller]
    · exact fun p hp => ⟨before.board 0 p hp,before.origins 0 p hp⟩
    · exact fun p hp => ⟨before.board 1 p hp,before.origins 1 p hp⟩
  have all : ∀ p ∈ board.val, p.card.val < 60 ∧ TokenOriginFrames.key p = true := by
    intro p member
    rw [objects] at member
    rcases List.mem_append.mp member with prior | new
    · exact here p prior
    · rw [List.mem_singleton.mp new]
      exact ⟨registered,by simp [TokenOriginFrames.key]⟩
  have boards : ∀ i : Fin 2, ∀ p ∈ r.seats.val[i.val].board.val,
      p.card.val < 60 ∧ TokenOriginFrames.key p = true := by
    rw [state]
    intro i
    fin_cases i <;> cases controller : spell.controller <;>
      simp [InteractionStack.popped,actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]
    all_goals first
      | exact all
      | exact fun p hp => ⟨before.board 0 p hp,before.origins 0 p hp⟩
      | exact fun p hp => ⟨before.board 1 p hp,before.origins 1 p hp⟩
  refine ⟨⟨⟨⟨inventory,⟨?_,?_,?_⟩,events,fun i p hp => (boards i p hp).1⟩,recipe,?_⟩,?_,?_⟩,
    fun i p hp => (boards i p hp).2⟩
  · rw [state]
    exact ⟨fresh.below,fresh.unique⟩
  · unfold TokenCapacity.Budget
    have bound := recipe.1
    omega
  · unfold CounterCapacity.Budget
    have bound := recipe.2
    omega
  · rw [state]
    exact ⟨temporary.nonnegative,temporary.power,temporary.toughness⟩
  · rw [state]
    intro entry member
    rw [pending] at member
    rcases List.mem_append.mp member with old | new
    · exact before.pending entry old
    · exact SharedTriggerRegistry.emitted spell.card registered spell.controller g.next_id .EntersBattlefield entry new
  · rw [state]
    exact SharedPayload.popped g.stack.val rest.val spell before.payloads stack

/-- Allocation and pending-vector readiness follow the initialized lifetime
budgets; callers do not supply a finite-deck bound on battlefield objects. -/
@[step] theorem ready (decks : Player → cards.Deck) (g : Game)
    (before : SharedObjectCore.Core decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (damage : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedObjectCore.Core decks r ⦄ := by
  have bounds := SharedRecipeReadiness.deaths decks g before.toRecipe
  apply resolves decks g before rest spell ordinary stack damage program
  · have all : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length ≤ 240 := by
      cases spell.controller
      · exact bounds.boards 0
      · exact bounds.boards 1
    have big : 240 < Usize.max := by scalar_tac
    omega
  · have room := bounds.room
    omega

#print axioms ready

#print axioms creature_move
#print axioms resolves
end SharedCreatureCore
