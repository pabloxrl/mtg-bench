import ManaOrderDestructionTransport
import ManaOrderModificationTransport
import ManaOrderDrawTransport

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderProgramTransport
open ManaOrder ManaObservation ManaOrderCleanup

/-- Derived from the initialized and preserved game invariant at resolution. -/
structure Ready (g : Game) : Prop where
  cards : ∀ p ∈ InteractionLandDamage.board g, p.card.val < 52
  unique : (InteractionIdentity.ids g).Nodup
  physical : ∀ p ∈ InteractionLandDamage.board g, p.token = none

theorem slot_equal {g h} (same : State g h) (program : spells.Program) (targets : Targets) (slot : spells.TargetSlot) :
    SpellTargets.slotLegal g program targets slot = SpellTargets.slotLegal h program targets slot := by
  cases filter : SpellTargets.filterFor program.targets slot <;>
    cases target : SpellCharacteristics.selectedTarget slot targets <;>
    simp [SpellTargets.slotLegal,filter,target,target_legal_equal same]

theorem draw {g h a b : Game} {spell : StackSpell} {amount : U16} {first second fa fb : Bool}
    (same : State g h)
    (left : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) first second fa a)
    (right : SpellInstruction.Effect h spell (.Draw .Controller (.Fixed amount)) first second fb b) :
    State a b ∧ fa = fb := by
  obtain ⟨sa,ha,rfl⟩ := left
  obtain ⟨sb,hb,rfl⟩ := right
  have drawn := ManaOrderDrawTransport.seats (seats same spell.controller) ha hb
  exact ⟨ManaOrderSpellTransport.replaced same spell.controller drawn.1,drawn.2⟩

theorem modify {g h a b : Game} {id : U8} {change : spells.Modification}
    (same : State g h) (left : SpellModify.ModifiedGame g a change id)
    (right : SpellModify.ModifiedGame h b change id) : State a b := by
  obtain ⟨a0,a1,ha0,ha1,rfl⟩ := left
  obtain ⟨b0,b1,hb0,hb1,rfl⟩ := right
  have updated {s t : Seat} {x y : alloc.vec.Vec Permanent} (old : Seats s t)
      (left : SpellModify.BoardResult s.board x change id)
      (right : SpellModify.BoardResult t.board y change id) : Seats {s with board := x} {t with board := y} := by
    have colors := ManaOrderModificationTransport.colors old.colors left right
    exact {old with board := ⟨ManaOrderModificationTransport.board old.board.1 left right,colors.1⟩,colors}
  have pair := ManaOrderSpellTransport.pair same
    (updated (seats same .One) ha0 hb0) (updated (seats same .Two) ha1 hb1)
  simpa [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player] using pair

theorem instruction {g h a b : Game} {spell : StackSpell} {program : spells.Program} {fa fb : Bool}
    (same : State g h) (ready : Ready g) (ready' : Ready h)
    (selected : SpellProgramFacts.Selected program.first)
    (left : SpellInstruction.Effect g spell program.first
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) fa a)
    (right : SpellInstruction.Effect h spell program.first
      (SpellTargets.slotLegal h program spell.targets .First)
      (SpellTargets.slotLegal h program spell.targets .Second) fb b) : State a b ∧ fa = fb := by
  have first := slot_equal same program spell.targets .First
  have second := slot_equal same program spell.targets .Second
  rw [← first,← second] at right
  cases instruction : program.first with
  | Damage source slot quantity => cases quantity; simp [instruction,SpellProgramFacts.Selected] at selected
  | AddCounters slot quantity => cases quantity; simp [instruction,SpellProgramFacts.Selected] at selected
  | CreateTokens binding definition quantity => cases quantity; simp [instruction,SpellProgramFacts.Selected] at selected
  | Draw binding quantity =>
    cases binding; cases quantity
    exact draw same (by simpa only [instruction] using left) (by simpa only [instruction] using right)
  | Destroy slot =>
    cases slot <;> simp only [instruction,SpellProgramFacts.Selected] at selected
    simp only [instruction,SpellInstruction.Effect] at left right
    refine ⟨?_,left.1.trans right.1.symm⟩
    cases chosen : SpellInstruction.selected spell .First
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) with
    | none => simp only [chosen] at left right; rw [left.2,right.2]; exact same
    | some target =>
      cases target with
      | Player player => simp only [chosen] at left right; rw [left.2,right.2]; exact same
      | Creature id =>
        obtain ⟨filter,legal⟩ := SpellLandPreservation.selected_legal chosen
        have legal' : SpellTargets.legal h filter (.Creature id) = true := by rw [← target_legal_equal same]; exact legal
        exact ManaOrderDestructionTransport.game same
          (by simpa only [chosen] using left.2) (by simpa only [chosen] using right.2)
          (InteractionLandDamage.land_not_target ready.physical ready.unique (SpellLandPreservation.legal_creature ready.cards legal))
          (InteractionLandDamage.land_not_target ready'.physical ready'.unique (SpellLandPreservation.legal_creature ready'.cards legal'))
  | Modify slot change =>
    cases slot <;> simp only [instruction,SpellProgramFacts.Selected] at selected
    simp only [instruction,SpellInstruction.Effect] at left right
    refine ⟨?_,left.1.trans right.1.symm⟩
    cases chosen : SpellInstruction.selected spell .First
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) with
    | none => simp only [chosen] at left right; rw [left.2,right.2]; exact same
    | some target =>
      cases target with
      | Player player => simp only [chosen] at left right; rw [left.2,right.2]; exact same
      | Creature id => exact modify same (by simpa only [chosen] using left.2) (by simpa only [chosen] using right.2)

theorem executed {g h a b : Game} {spell : StackSpell} {program : spells.Program} {fa fb : Bool}
    (same : State g h) (ready : Ready g) (ready' : Ready h) (supported : spell.card.val < 52)
    (ability : (Mana.facts spell.card).ability = .Spell program)
    (left : SpellProgram.Executed g a spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) fa)
    (right : SpellProgram.Executed h b spell program
      (SpellTargets.slotLegal h program spell.targets .First)
      (SpellTargets.slotLegal h program spell.targets .Second) fb) : State a b ∧ fa = fb := by
  have selected := SpellProgramFacts.selected spell.card supported program ability
  have first := slot_equal same program spell.targets .First
  have second := slot_equal same program spell.targets .Second
  unfold SpellProgram.Executed at left right
  rw [← first,← second] at right
  split at left
  next enabled =>
    simp only [enabled,↓reduceIte] at right
    obtain ⟨ma,failedA,headA,tailA⟩ := left
    obtain ⟨mb,failedB,headB,tailB⟩ := right
    simp only [selected.1] at tailA tailB
    rw [tailA.1,tailA.2,tailB.1,tailB.2]
    exact instruction same ready ready' selected.2 headA (by simpa only [← first,← second] using headB)
  next disabled =>
    simp only [disabled,↓reduceIte] at right
    rw [left.1,left.2,right.1,right.2]
    exact ⟨same,rfl⟩

end ManaOrderProgramTransport
