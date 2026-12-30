import SharedTemporaryInstruction
import SharedIdentity

open Aeneas Aeneas.Std mtg_engine
namespace SharedTemporaryProgram
open SpellResource SpellResourcePost SpellResourceInstruction

def Safe (p : spells.Program) : Prop := SharedTemporaryInstruction.Safe p.first ∧
  ∀ instruction, p.second = some instruction → SharedTemporaryInstruction.Safe instruction

def charge (p : spells.Program) : Nat :=
  SpellResourceInstruction.charge p.first + (p.second.map SpellResourceInstruction.charge).getD 0

theorem sequenced (g after : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool) (safe : Safe p)
    (effect : SharedProgram.Sequenced g after spell p first second failed)
    (fresh : InteractionIdentity.Fresh g) (positive : Nonnegative g) : Growth g after (charge p) := by
  obtain ⟨middle,failedHead,head,tail⟩ := effect
  have one := SharedTemporaryInstruction.instruction g middle spell p.first first second failedHead
    safe.1 head fresh positive
  cases next : p.second with
  | none =>
    simp only [next] at tail
    rw [tail.1]
    simpa [charge,next] using one
  | some instruction =>
    simp only [next] at tail
    obtain ⟨failedNext,effect,combined⟩ := tail
    have freshNext := SharedIdentity.instruction g middle spell p.first first second failedHead head fresh
    have two := SharedTemporaryInstruction.instruction middle after spell instruction first second failedNext
      (safe.2 instruction next) effect freshNext one.nonnegative
    refine ⟨two.nonnegative,?_,?_,one.grave.trans two.grave⟩
    · have a := one.power; have b := two.power
      simp only [charge,next,Option.map_some,Option.getD_some,Nat.cast_add]
      omega
    · have a := one.toughness; have b := two.toughness
      simp only [charge,next,Option.map_some,Option.getD_some,Nat.cast_add]
      omega

theorem executed (g after : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool) (safe : Safe p)
    (effect : SharedProgram.Executed g after spell p first second failed)
    (fresh : InteractionIdentity.Fresh g) (positive : Nonnegative g) : Growth g after (charge p) := by
  unfold SharedProgram.Executed at effect
  split_ifs at effect
  · exact sequenced g after spell p first second failed safe effect fresh positive
  · rw [effect.1]
    exact weaken g g 0 _ (unchanged g positive) (Nat.zero_le _)

theorem ordinary_catalog (card : cards.Card) (registered : card.val < 60)
    (p : spells.Program) (definition : (Mana.facts card).ability = .Spell p) :
    Safe p ∧ charge p = credit card := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ p, facts.ability = .Spell p → Safe p ∧ charge p = credit (Usize.ofNat i.val (by scalar_tac)) := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp [Safe,SharedTemporaryInstruction.Safe,charge,SpellResourceInstruction.charge,credit]
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered) p definition

theorem trigger_catalog (card : cards.Card) (registered : card.val < 60)
    (ability : triggers.Ability) (definition : (Mana.facts card).ability = .Triggered ability) :
    Safe ability.program ∧ charge ability.program = 0 := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability, facts.ability = .Triggered ability → Safe ability.program ∧ charge ability.program = 0 := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp [Safe,SharedTemporaryInstruction.Safe,charge,SpellResourceInstruction.charge]
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered) ability definition

#print axioms executed
#print axioms ordinary_catalog
#print axioms trigger_catalog
end SharedTemporaryProgram
