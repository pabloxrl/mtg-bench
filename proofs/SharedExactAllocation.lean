import SharedRecipeResources
import SharedPowerBound

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactAllocation
noncomputable section

/-- The allocation ceiling retains the actual two recipes, rather than combining
independent worst cases from incompatible decks. Counter credits remain separate. -/
def allocation (d : cards.Deck) : Nat :=
  (Foundation.deckList d |>.map TokenCapacity.card).sum

def limit (decks : Player → cards.Deck) : Nat :=
  allocation (decks .One) + allocation (decks .Two)

def Budget (decks : Player → cards.Deck) (g : Game) : Prop :=
  g.next_id.val + TokenCapacity.remaining g ≤ limit decks ∧
    CounterCapacity.used g + CounterCapacity.remaining g ≤ 16

theorem limit_bound (decks : Player → cards.Deck) : limit decks ≤ 120 := by
  have one := SharedRecipeResources.deck_tokens (decks .One)
  have two := SharedRecipeResources.deck_tokens (decks .Two)
  unfold limit allocation
  omega

theorem opening_seat (d : cards.Deck) (s : Seat) (m b : U8)
    (h : OpeningInvariant.SeatInv d s m b) : TokenCapacity.seat s ≤ allocation d := by
  have tokens := (h.cards.map TokenCapacity.card).sum_eq
  simp only [List.map_append,List.sum_append] at tokens
  simp only [TokenCapacity.seat,h.board,List.map_nil,List.sum_nil,Nat.add_zero,allocation]
  omega

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Budget (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (OpeningInvariant.initialized seed decks)
    (SharedRecipeResources.initialized seed decks))
  rintro g ⟨h,recipe⟩
  have one := opening_seat _ _ _ _ (h.seats 0)
  have two := opening_seat _ _ _ _ (h.seats 1)
  refine ⟨?_,recipe.2⟩
  simp only [TokenCapacity.remaining,h.nextId,h.stack,h.triggers_empty,List.map_nil,List.sum_nil,
    limit,OpeningTransition.actorFin,OpeningTransition.actorIndex,OpeningRound.get] at one two ⊢
  simp at one two
  simpa using Nat.add_le_add one two

/-- Unspent slack is reserved through the existing extracted program theorem;
the tighter limits therefore survive every instruction, not only allocation. -/
theorem program (decks : Player → cards.Deck) (g after : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool)
    (effect : SharedProgram.Executed g after spell p first second failed)
    (fresh : InteractionIdentity.Fresh g)
    (tokens : g.next_id.val + TokenCapacity.remaining g + TokenCapacity.program p ≤ limit decks)
    (counters : CounterCapacity.used g + CounterCapacity.remaining g + CounterCapacity.program p ≤ 16) :
    InteractionIdentity.Fresh after ∧ Budget decks after := by
  have bound := limit_bound decks
  have reserved : SharedInstructionCredits.Reserved g
      (TokenCapacity.program p + (240 - limit decks)) (CounterCapacity.program p + 304) := by
    unfold SharedInstructionCredits.Reserved
    constructor <;> omega
  have result := SharedProgramCredits.executed g after spell p first second failed
    (TokenCapacity.program p + (240 - limit decks)) (CounterCapacity.program p + 304)
    effect fresh reserved (by omega) (by omega)
  refine ⟨result.1,?_⟩
  have bound := result.2
  unfold SharedInstructionCredits.Reserved at bound
  unfold Budget
  constructor <;> omega

theorem removal (decks : Player → cards.Deck) (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) (budget : Budget decks g) : Budget decks after := by
  have tokens := TriggerDeathRemoval.credits g after dt effect
  have counters := CounterCreditRemoval.credits g after dt effect
  unfold Budget at budget ⊢
  constructor
  · simpa only [tokens.1,tokens.2] using budget.1
  · omega

theorem cleanup (decks : Player → cards.Deck) (g pruned : Game) (effect : SharedCleanup.Post g pruned)
    (budget : Budget decks g) : Budget decks pruned := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  have preserved := removal decks g cleared (Array.repeat 240#usize false) removed budget
  rw [frame]
  exact preserved

theorem seated (decks : Player → cards.Deck) (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card)
    (budget : Budget decks g) : Budget decks {g with seats := SpellPost.seated g spell grave} := by
  cases controller : spell.controller <;>
    simpa [Budget,TokenCapacity.remaining,TokenCapacity.seat,
      CounterCapacity.used,CounterCapacity.remaining,CounterCapacity.seat,
      SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,
      Array.set_val_eq,controller] using budget

theorem ordinary_cleanup (decks : Player → cards.Deck) (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) (budget : Budget decks g) : Budget decks pruned := by
  obtain ⟨grave,added,post⟩ := effect
  exact cleanup decks _ pruned post (seated decks g spell grave budget)

theorem finish (decks : Player → cards.Deck) (g : Game) (controller : Player) (failed : Bool) (budget : Budget decks g) :
    Budget decks (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact budget

theorem popped (decks : Player → cards.Deck) (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (p : spells.Program) (top : g.stack.val = rest.val ++ [spell])
    (source : SharedReservation.Source spell p) (budget : Budget decks g) :
    (InteractionStack.popped g rest).next_id.val + TokenCapacity.remaining (InteractionStack.popped g rest) +
        TokenCapacity.program p ≤ limit decks ∧
      CounterCapacity.used (InteractionStack.popped g rest) + CounterCapacity.remaining (InteractionStack.popped g rest) +
        CounterCapacity.program p ≤ 16 := by
  have costs := SharedReservation.costs spell p source
  simp only [Budget,InteractionStack.popped,TokenCapacity.remaining,CounterCapacity.remaining,
    CounterCapacity.used,top,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at budget ⊢
  constructor <;> omega

@[step] theorem ability (decks : Player → cards.Deck) (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (p : spells.Program) (source : U8) (payload : spell.ability = some (source,p))
    (top : g.stack.val = rest.val ++ [spell])
    (domain : SharedAbilityPost.Composition (InteractionStack.popped g rest) spell p)
    (fresh : InteractionIdentity.Fresh g) (budget : Budget decks g) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget decks r ⦄ := by
  have reservation := popped decks g rest spell p top (Or.inl ⟨source,payload⟩) budget
  rw [ActivatedResolution.dispatch _ spell source p payload]
  apply WP.spec_mono (SharedAbilityPost.resolves _ spell p source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have allocated := program decks _ after spell p _ _ failed effects
    ⟨fresh.below,fresh.unique⟩ reservation.1 reservation.2
  rw [state]
  exact finish decks pruned spell.controller failed (cleanup decks after pruned post allocated.2)

@[step] theorem ordinary (decks : Player → cards.Deck) (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (p : spells.Program) (payload : spell.ability = none) (registered : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Spell p)
    (top : g.stack.val = rest.val ++ [spell])
    (domain : SharedOrdinaryPost.Composition (InteractionStack.popped g rest) spell p)
    (fresh : InteractionIdentity.Fresh g) (budget : Budget decks g) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget decks r ⦄ := by
  have reservation := popped decks g rest spell p top (Or.inr ⟨payload,definition⟩) budget
  rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
  apply WP.spec_mono (SharedOrdinaryPost.resolves _ spell p payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have allocated := program decks _ after spell p _ _ failed effects
    ⟨fresh.below,fresh.unique⟩ reservation.1 reservation.2
  rw [state]
  exact finish decks pruned spell.controller failed (ordinary_cleanup decks after pruned spell post allocated.2)

#print axioms initialized
#print axioms program
#print axioms removal
#print axioms ability
#print axioms ordinary
end
end SharedExactAllocation
