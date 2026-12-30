import SharedTemporaryFragment
import SharedRecipeReadiness

open Aeneas Aeneas.Std mtg_engine
namespace SharedFragmentCore
open SharedInventoryFragment (Held)
noncomputable section

/-- The state between ordered instructions retains the popped physical card
and reserves unspent allocation, counters and temporary-modification credit. -/
structure Core (decks : Player → cards.Deck) (g : Game) (held : Held)
    (tokens counters temporary : Nat) : Prop where
  inventory : SharedInventoryFragment.Conserved decks g held
  fresh : InteractionIdentity.Fresh g
  reserved : SharedInstructionCredits.Reserved g tokens counters
  events : EventCapacity.Budget g
  board : SharedBoardRegistry.Registered g
  stats : SharedTemporaryFragment.Budget g held temporary

theorem resources {decks g held tokens counters temporary}
    (before : Core decks g held tokens counters temporary) : SharedPostResources.Bundle g := by
  have reserve := before.reserved
  unfold SharedInstructionCredits.Reserved at reserve
  refine ⟨before.fresh,?_,?_⟩
  · unfold TokenCapacity.Budget; omega
  · unfold CounterCapacity.Budget; omega

theorem ordinary (decks : Player → cards.Deck) (g : Game) (rest : alloc.vec.Vec StackSpell)
    (spell : StackSpell) (p : spells.Program) (payload : spell.ability = none)
    (definition : (Mana.facts spell.card).ability = .Spell p) (registered : spell.card.val < 60)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedRecipeCore.Core decks g) :
    Core decks (InteractionStack.popped g rest) (SharedInventoryFragment.ordinary spell)
      (TokenCapacity.program p) (CounterCapacity.program p) (SharedTemporaryProgram.charge p) := by
  have reservation := SharedReservation.popped g rest spell p top (Or.inr ⟨payload,definition⟩) before.resources
  have temporary := SharedTemporaryFragment.popped g rest spell before.temporary
  have charge := (SharedTemporaryProgram.ordinary_catalog spell.card registered p definition).2
  rw [← charge] at temporary
  exact ⟨SharedInventoryFragment.popped decks g rest spell payload top before.inventory,
    reservation.1,reservation.2,SharedCore.popped_events g rest spell top before.events,before.board,temporary⟩

theorem ability (decks : Player → cards.Deck) (g : Game) (rest : alloc.vec.Vec StackSpell)
    (spell : StackSpell) (p : spells.Program) (source : U8) (payload : spell.ability = some (source,p))
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedRecipeCore.Core decks g)
    (charge : SharedTemporaryProgram.charge p = 0) :
    Core decks (InteractionStack.popped g rest) (fun _ => [])
      (TokenCapacity.program p) (CounterCapacity.program p) (SharedTemporaryProgram.charge p) := by
  have reservation := SharedReservation.popped g rest spell p top (Or.inl ⟨source,payload⟩) before.resources
  rw [charge]
  exact ⟨SharedInventoryFragment.whole decks _
      (SharedCore.popped_ability decks g rest spell source p payload top before.inventory),
    reservation.1,reservation.2,SharedCore.popped_events g rest spell top before.events,before.board,
    SharedTemporaryFragment.whole _ ⟨before.temporary.nonnegative,before.temporary.power,before.temporary.toughness⟩⟩

theorem instruction (decks : Player → cards.Deck) (g after : Game) (held : Held)
    (tokens counters temporary : Nat) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool) (before : Core decks g held tokens counters temporary)
    (effect : SharedInstruction.Effect g spell instruction first second failed after)
    (origin : spell.card.val < 60) (safe : SharedTemporaryInstruction.Safe instruction)
    (tokenRoom : TokenCapacity.instruction instruction ≤ tokens)
    (counterRoom : CounterCapacity.instruction instruction ≤ counters)
    (temporaryRoom : SpellResourceInstruction.charge instruction ≤ temporary) :
    Core decks after held (tokens - TokenCapacity.instruction instruction)
      (counters - CounterCapacity.instruction instruction) (temporary - SpellResourceInstruction.charge instruction) := by
  have unique : SharedInstructionCredits.Unique g := by
    have ids := before.fresh.unique
    unfold SharedInstructionCredits.Unique
    apply List.Nodup.of_map (f := UScalar.val)
    simpa [InteractionIdentity.ids,List.map_append,List.map_map,Function.comp_def] using ids
  exact ⟨SharedInventoryFragment.instruction decks g after held spell instruction first second failed before.inventory effect,
    SharedIdentity.instruction g after spell instruction first second failed effect before.fresh,
    SharedInstructionCredits.instruction g after spell instruction first second failed tokens counters effect unique before.reserved tokenRoom counterRoom,
    by simpa only [EventCapacity.Budget,SharedEventInstruction.instruction g after spell instruction first second failed effect] using before.events,
    SharedBoardRegistry.instruction g after spell instruction first second failed effect before.board origin,
    SharedTemporaryFragment.instruction g after held temporary spell instruction first second failed before.stats before.fresh safe temporaryRoom effect⟩


theorem program (decks : Player → cards.Deck) (g after : Game) (held : Held)
    (tokens counters temporary : Nat) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool) (before : Core decks g held tokens counters temporary)
    (effect : SharedProgram.Executed g after spell p first second failed)
    (origin : spell.card.val < 60) (safe : SharedTemporaryProgram.Safe p)
    (tokenRoom : TokenCapacity.program p ≤ tokens)
    (counterRoom : CounterCapacity.program p ≤ counters)
    (temporaryRoom : SharedTemporaryProgram.charge p ≤ temporary) :
    Core decks after held (tokens - TokenCapacity.program p)
      (counters - CounterCapacity.program p) (temporary - SharedTemporaryProgram.charge p) := by
  have reserved := SharedProgramCredits.executed g after spell p first second failed tokens counters
    effect before.fresh before.reserved tokenRoom counterRoom
  exact ⟨SharedInventoryFragment.program decks g after held spell p first second failed before.inventory effect,
    reserved.1,reserved.2,
    by simpa only [EventCapacity.Budget,SharedEventProgram.executed g after spell p first second failed effect] using before.events,
    SharedRegisteredProgram.executed g after spell p first second failed effect before.board origin,
    SharedTemporaryFragment.growth g after held temporary _ before.stats temporaryRoom
      (SharedTemporaryProgram.executed g after spell p first second failed safe effect before.fresh before.stats.nonnegative)⟩

#print axioms program
#print axioms ordinary
#print axioms ability
#print axioms instruction
end
end SharedFragmentCore
