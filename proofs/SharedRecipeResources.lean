import SharedReservation

open Aeneas Aeneas.Std mtg_engine
namespace SharedRecipeResources
noncomputable section

/-- Recipe-specific bounds strengthen the generic registry capacity. Credits
still follow actual programs, pending events and allocated objects. -/
def Budget (g : Game) : Prop :=
  g.next_id.val + TokenCapacity.remaining g ≤ 120 ∧
    CounterCapacity.used g + CounterCapacity.remaining g ≤ 16

set_option maxHeartbeats 2000000 in
theorem deck_tokens (d : cards.Deck) :
    (Foundation.deckList d |>.map TokenCapacity.card).sum ≤ 60 := by
  cases d <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem deck_counters (d : cards.Deck) :
    (Foundation.deckList d |>.map CounterCapacity.card).sum ≤ 8 := by
  cases d <;> decide +kernel

theorem opening_seat (d : cards.Deck) (s : Seat) (m b : U8)
    (h : OpeningInvariant.SeatInv d s m b) :
    TokenCapacity.seat s ≤ 60 ∧ CounterCapacity.seat s ≤ 8 := by
  have tokens := (h.cards.map TokenCapacity.card).sum_eq
  have counters := (h.cards.map CounterCapacity.card).sum_eq
  have tokenBound := deck_tokens d
  have counterBound := deck_counters d
  simp only [List.map_append,List.sum_append] at tokens counters
  simp only [TokenCapacity.seat,CounterCapacity.seat,h.board,List.map_nil,List.sum_nil,Nat.add_zero]
  omega

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Budget g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  have one := opening_seat _ _ _ _ (h.seats 0)
  have two := opening_seat _ _ _ _ (h.seats 1)
  simp only [OpeningRound.get] at one two
  have b0 := (h.seats 0).board
  have b1 := (h.seats 1).board
  change g.seats.val[0].board.val = [] at b0
  change g.seats.val[1].board.val = [] at b1
  simp only [Budget,TokenCapacity.remaining,CounterCapacity.remaining,CounterCapacity.used,
    h.nextId,h.stack,h.triggers_empty,b0,b1,List.map_nil,List.sum_nil]
  simp at one two
  omega

/-- Unspent slack is reserved through the existing extracted program theorem;
the tighter limits therefore survive every instruction, not only allocation. -/
theorem program (g after : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool)
    (effect : SharedProgram.Executed g after spell p first second failed)
    (fresh : InteractionIdentity.Fresh g)
    (tokens : g.next_id.val + TokenCapacity.remaining g + TokenCapacity.program p ≤ 120)
    (counters : CounterCapacity.used g + CounterCapacity.remaining g + CounterCapacity.program p ≤ 16) :
    InteractionIdentity.Fresh after ∧ Budget after := by
  have reserved : SharedInstructionCredits.Reserved g
      (TokenCapacity.program p + 120) (CounterCapacity.program p + 304) := by
    unfold SharedInstructionCredits.Reserved
    constructor <;> omega
  have result := SharedProgramCredits.executed g after spell p first second failed
    (TokenCapacity.program p + 120) (CounterCapacity.program p + 304)
    effect fresh reserved (by omega) (by omega)
  refine ⟨result.1,?_⟩
  have bound := result.2
  unfold SharedInstructionCredits.Reserved at bound
  unfold Budget
  constructor <;> omega

theorem removal (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) (budget : Budget g) : Budget after := by
  have tokens := TriggerDeathRemoval.credits g after dt effect
  have counters := CounterCreditRemoval.credits g after dt effect
  unfold Budget at budget ⊢
  constructor
  · simpa only [tokens.1,tokens.2] using budget.1
  · omega

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned)
    (budget : Budget g) : Budget pruned := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  have preserved := removal g cleared (Array.repeat 240#usize false) removed budget
  rw [frame]
  exact preserved

theorem seated (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card)
    (budget : Budget g) : Budget {g with seats := SpellPost.seated g spell grave} := by
  cases controller : spell.controller <;>
    simpa [Budget,TokenCapacity.remaining,TokenCapacity.seat,
      CounterCapacity.used,CounterCapacity.remaining,CounterCapacity.seat,
      SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,
      Array.set_val_eq,controller] using budget

theorem ordinary_cleanup (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) (budget : Budget g) : Budget pruned := by
  obtain ⟨grave,added,post⟩ := effect
  exact cleanup _ pruned post (seated g spell grave budget)

theorem finish (g : Game) (controller : Player) (failed : Bool) (budget : Budget g) :
    Budget (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact budget

theorem popped (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (p : spells.Program) (top : g.stack.val = rest.val ++ [spell])
    (source : SharedReservation.Source spell p) (budget : Budget g) :
    (InteractionStack.popped g rest).next_id.val + TokenCapacity.remaining (InteractionStack.popped g rest) +
        TokenCapacity.program p ≤ 120 ∧
      CounterCapacity.used (InteractionStack.popped g rest) + CounterCapacity.remaining (InteractionStack.popped g rest) +
        CounterCapacity.program p ≤ 16 := by
  have costs := SharedReservation.costs spell p source
  simp only [Budget,InteractionStack.popped,TokenCapacity.remaining,CounterCapacity.remaining,
    CounterCapacity.used,top,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at budget ⊢
  constructor <;> omega

@[step] theorem ability (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (p : spells.Program) (source : U8) (payload : spell.ability = some (source,p))
    (top : g.stack.val = rest.val ++ [spell])
    (domain : SharedAbilityPost.Composition (InteractionStack.popped g rest) spell p)
    (fresh : InteractionIdentity.Fresh g) (budget : Budget g) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget r ⦄ := by
  have reservation := popped g rest spell p top (Or.inl ⟨source,payload⟩) budget
  rw [ActivatedResolution.dispatch _ spell source p payload]
  apply WP.spec_mono (SharedAbilityPost.resolves _ spell p source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have allocated := program _ after spell p _ _ failed effects
    ⟨fresh.below,fresh.unique⟩ reservation.1 reservation.2
  rw [state]
  exact finish pruned spell.controller failed (cleanup after pruned post allocated.2)

@[step] theorem ordinary (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (p : spells.Program) (payload : spell.ability = none) (registered : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Spell p)
    (top : g.stack.val = rest.val ++ [spell])
    (domain : SharedOrdinaryPost.Composition (InteractionStack.popped g rest) spell p)
    (fresh : InteractionIdentity.Fresh g) (budget : Budget g) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget r ⦄ := by
  have reservation := popped g rest spell p top (Or.inr ⟨payload,definition⟩) budget
  rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
  apply WP.spec_mono (SharedOrdinaryPost.resolves _ spell p payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have allocated := program _ after spell p _ _ failed effects
    ⟨fresh.below,fresh.unique⟩ reservation.1 reservation.2
  rw [state]
  exact finish pruned spell.controller failed (ordinary_cleanup after pruned spell post allocated.2)

#print axioms initialized
#print axioms program
#print axioms removal
#print axioms ability
#print axioms ordinary
end
end SharedRecipeResources
