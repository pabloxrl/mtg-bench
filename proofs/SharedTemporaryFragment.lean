import SharedInventoryFragment
import SharedTemporaryInstruction

open Aeneas Aeneas.Std mtg_engine
namespace SharedTemporaryFragment
open SpellResource SharedInventoryFragment

def heldCredit (held : Held) : Nat := credits (held .One) + credits (held .Two)

/-- A resolving physical spell reserves its unspent modification charge.
The held card is counted once, even while neither on stack nor in graveyard. -/
structure Budget (g : Game) (held : Held) (remaining : Nat) : Prop where
  nonnegative : SpellResourcePost.Nonnegative g
  power : power g + remaining ≤ graveCredit g + heldCredit held
  toughness : toughness g + remaining ≤ graveCredit g + heldCredit held

theorem whole (g : Game) (before : SpellResource.Budget g) : Budget g (fun _ => []) 0 := by
  refine ⟨before.nonnegative,?_,?_⟩ <;>
    simpa [heldCredit,SpellResource.credits] using (by first | exact before.power | exact before.toughness)

theorem ordinary_credit (spell : StackSpell) : heldCredit (ordinary spell) = credit spell.card := by
  cases owner : spell.controller <;> simp [heldCredit,ordinary,SpellResource.credits,owner]

theorem popped (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (before : SpellResource.Budget g) :
    Budget (InteractionStack.popped g rest) (ordinary spell) (credit spell.card) := by
  refine ⟨before.nonnegative,?_,?_⟩
  · simp only [ordinary_credit]
    have bound := before.power
    change power g + ↑(credit spell.card) ≤ ↑(graveCredit g + credit spell.card)
    omega
  · simp only [ordinary_credit]
    have bound := before.toughness
    change toughness g + ↑(credit spell.card) ≤ ↑(graveCredit g + credit spell.card)
    omega

theorem growth (g after : Game) (held : Held) (remaining cost : Nat)
    (before : Budget g held remaining) (enough : cost ≤ remaining)
    (effect : SpellResourcePost.Growth g after cost) : Budget after held (remaining - cost) := by
  refine ⟨effect.nonnegative,?_,?_⟩
  · have old := before.power
    have change := effect.power
    have grave := effect.grave
    omega
  · have old := before.toughness
    have change := effect.toughness
    have grave := effect.grave
    omega

theorem instruction (g after : Game) (held : Held) (remaining : Nat)
    (spell : StackSpell) (instruction : spells.Instruction) (first second failed : Bool)
    (before : Budget g held remaining) (fresh : InteractionIdentity.Fresh g)
    (safe : SharedTemporaryInstruction.Safe instruction)
    (enough : SpellResourceInstruction.charge instruction ≤ remaining)
    (effect : SharedInstruction.Effect g spell instruction first second failed after) :
    Budget after held (remaining - SpellResourceInstruction.charge instruction) := by
  exact growth g after held remaining _ before enough
    (SharedTemporaryInstruction.instruction g after spell instruction first second failed safe effect fresh before.nonnegative)

theorem bounded (decks : Player → cards.Deck) (g : Game) (held : Held) (remaining : Nat)
    (inventory : Conserved decks g held) (before : Budget g held remaining) :
    SpellTemporaryBounds.Bounded 18 g := by
  have credit := SharedInventoryFragment.credits decks g held inventory
  have bp := before.power
  have bt := before.toughness
  simp only [heldCredit] at bp bt
  intro i p hp
  have member : p ∈ objects g := by
    fin_cases i <;> simp only [objects,List.mem_append]
    · exact Or.inl hp
    · exact Or.inr hp
  have positive := before.nonnegative p member
  have pow := member_le_sum (objects g) (fun p => p.temporary.power.val) p member
    (fun p hp => (before.nonnegative p hp).1)
  have tough := member_le_sum (objects g) (fun p => p.temporary.toughness.val) p member
    (fun p hp => (before.nonnegative p hp).2)
  simp only [power,toughness] at bp bt
  simp only [SpellTemporaryBounds.Stats]
  omega

#print axioms popped
#print axioms instruction
#print axioms bounded
end SharedTemporaryFragment
