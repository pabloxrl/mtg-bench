import SharedIdentity
import SharedProgram

open Aeneas Aeneas.Std mtg_engine
namespace SharedBoardRegistry

def Registered (g : Game) : Prop :=
  ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 60

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Registered g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h i p member
  have empty := (h.seats i).board
  simp only [OpeningRound.get] at empty
  simp [empty] at member

theorem nonallocating (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool) (domain : SpellNoAllocation.Instruction instruction)
    (effect : SpellInstruction.Effect g spell instruction first second failed after)
    (before : Registered g) : Registered after := by
  have retained := SpellObjects.instruction g after spell instruction first second failed domain effect
  intro i p member
  obtain ⟨old,oldMember,same⟩ := List.mem_map.mp ((retained i).subset (List.mem_map.mpr ⟨p,member,rfl⟩))
  have card := congrArg Prod.snd same
  change old.card.val = p.card.val at card
  rw [← card]
  exact before i old oldMember

theorem destroyed (g after : Game) (id : U8) (effect : SharedDestroy.Destroyed g id after)
    (before : Registered g) : Registered after := by
  obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,pending,rfl⟩ := effect
  intro i p member
  fin_cases i
  · simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.2,SpellDestroy.retained] at member
    exact before 0 p member.1
  · simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h1.2,SpellDestroy.retained] at member
    exact before 1 p member.1

/-- Token origin handles stay registered independently of physical inventory;
the allocating source carries the origin even after it has disappeared. -/
theorem allocated (g : Game) (origin : cards.Card) (definition : tokens.Definition)
    (player : Player) (amount : U16) (board : alloc.vec.Vec Permanent) (next : U8)
    (before : Registered g) (registered : origin.val < 60)
    (objects : board.val.map TokenObjects.view = (TokenAllocation.seatAt g player).board.val.map TokenObjects.view ++
      TokenObjects.created g.next_id.val origin definition amount.val) :
    Registered (TokenObjects.updated g player board next) := by
  have old : ∀ p ∈ (TokenAllocation.seatAt g player).board.val, p.card.val < 60 := by
    cases player
    · exact before 0
    · exact before 1
  have added : ∀ p ∈ board.val, p.card.val < 60 := by
    intro p member
    have present : TokenObjects.view p ∈ board.val.map TokenObjects.view := List.mem_map.mpr ⟨p,member,rfl⟩
    rw [objects] at present
    rcases List.mem_append.mp present with prior | token
    · obtain ⟨q,hq,same⟩ := List.mem_map.mp prior
      have equal := TokenObjects.view_injective same
      subst p
      exact old q hq
    · obtain ⟨n,_,same⟩ := List.mem_map.mp token
      have card := congrArg (fun entry : Nat × Permanent => entry.2.card) same
      change origin = p.card at card
      rw [← card]
      exact registered
  intro i
  fin_cases i <;> cases player <;>
    simp [TokenObjects.updated,TokenAllocation.seatAt,TokenAllocation.seatIndex,Array.set_val_eq]
  all_goals first | exact added | exact before 0 | exact before 1

theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instruction first second failed after)
    (before : Registered g) (origin : spell.card.val < 60) : Registered after := by
  cases instruction with
  | Damage source slot quantity => exact nonallocating g after spell (.Damage source slot quantity) first second failed (by trivial) effect before
  | Draw binding quantity => exact nonallocating g after spell (.Draw binding quantity) first second failed (by trivial) effect before
  | Modify slot change => exact nonallocating g after spell (.Modify slot change) first second failed (by trivial) effect before
  | AddCounters slot quantity => exact nonallocating g after spell (.AddCounters slot quantity) first second failed (by trivial) effect before
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      simpa only [same] using before
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        simpa only [same] using before
      | Creature id =>
        have hit : SharedDestroy.Destroyed g id after := by simpa only [choice] using effect.2
        exact destroyed g after id hit before
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,result,advanced,objects⟩ := effect
      rw [result]
      exact allocated g spell.card definition spell.controller amount board next before origin objects


#print axioms instruction
#print axioms initialized
#print axioms allocated
end SharedBoardRegistry
