import SpellInstruction

open Aeneas Aeneas.Std mtg_engine
namespace SpellRegistry

/-- The selected executable registry uses only single-instruction programs.
    Instruction support is wider than this shipped composition boundary. -/
def SupportedInstruction : spells.Instruction → Prop
  | .Draw .Controller (.Fixed amount) => amount.val ≤ 3
  | .Destroy .First => True
  | .Modify .First change =>
      0 ≤ change.power.val ∧ change.power.val ≤ 4 ∧
      0 ≤ change.toughness.val ∧ change.toughness.val ≤ 4
  | _ => False

theorem program_shape (card : cards.Card) (hc : card.val < 52) :
    ∀ program, (Mana.facts card).ability = .Spell program →
      program.second = none ∧ SupportedInstruction program.first := by
  have all : ∀ i : Fin 52, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
      ∀ program, f.ability = .Spell program →
        program.second = none ∧ SupportedInstruction program.first := by
    intro i f hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst f <;> simp [SupportedInstruction]
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

theorem base_toughness (card : cards.Card) (hc : card.val < 52) :
    (Mana.facts card).toughness.val ≤ 7 := by
  have all : ∀ i : Fin 52, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f → f.toughness.val ≤ 7 := by
    intro i f hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst f <;> simp
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

/-- Arithmetic safety follows from a structural temporary-stat budget and
    conserved forty-card zones, rather than an assumed successful execution. -/
theorem ready (g : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (supported : SupportedInstruction instruction)
    (zones : ∀ i : Fin 2, g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
      g.seats.val[i.val].graveyard.length + g.seats.val[i.val].board.length ≤ 40)
    (temporary : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val,
      0 ≤ p.temporary.power.val ∧ p.temporary.power.val ≤ 320 ∧
      0 ≤ p.temporary.toughness.val ∧ p.temporary.toughness.val ≤ 320)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52) :
    SpellInstruction.Ready g spell instruction := by
  cases instruction with
  | AddCounters _ _ | CreateTokens _ _ _ => contradiction
  | Damage source slot quantity => cases quantity; contradiction
  | Draw binding quantity =>
    cases binding
    cases quantity
    simp only [SpellInstruction.Ready]
    cases hc : spell.controller
    · have h := zones 0
      simp [alloc.vec.Vec.length] at h
      simp [TwoDeck.atPlayer,TwoDeck.player,hc]
      constructor <;> omega
    · have h := zones 1
      simp [alloc.vec.Vec.length] at h
      simp [TwoDeck.atPlayer,TwoDeck.player,hc]
      constructor <;> omega
  | Destroy slot =>
    cases slot <;> simp only [SupportedInstruction] at supported
    · refine ⟨?_,?_,cards⟩
      all_goals intro i; have h := zones i; omega
  | Modify slot change =>
    cases slot <;> simp only [SupportedInstruction] at supported
    · refine ⟨?_,?_⟩
      · intro i; have h := zones i; omega
      · intro i p hp
        have t := temporary i p hp
        simp only [SpellModify.Safe]
        omega

#print axioms program_shape
#print axioms ready
end SpellRegistry
