import SharedProgram
import SpellConservation

open Aeneas Aeneas.Std mtg_engine
namespace SharedConservation
open SpellDestroy (seatInventory)

/-- Shared effects may capture events as well as update zones and allocate
object identities. Control state and existing stack entries remain unchanged. -/
def Frame (g after : Game) : Prop :=
  after = {g with seats := after.seats, next_id := after.next_id, triggers := after.triggers}

def Conserved (g after : Game) : Prop :=
  Frame g after ∧ ∀ i : Fin 2,
    (seatInventory after.seats.val[i.val]).Perm (seatInventory g.seats.val[i.val])

theorem unchanged (g : Game) : Conserved g g := ⟨by cases g; rfl,fun _ => List.Perm.refl _⟩

theorem prior (g after : Game) (effect : SpellConservation.Conserved g after) : Conserved g after := by
  refine ⟨?_,effect.2⟩
  rw [effect.1]
  rfl

theorem destroy (g after : Game) (id : U8) (effect : SharedDestroy.Destroyed g id after) : Conserved g after := by
  obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,pending,rfl⟩ := effect
  refine ⟨rfl,?_⟩
  exact SpellDestroy.inventory_preserved g id
    (SpellDestroy.update (SpellDestroy.update g 0#usize (by decide) grave0 board0) 1#usize (by decide) grave1 board1)
    ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩

theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instruction first second failed after) : Conserved g after := by
  cases instruction with
  | Damage source slot quantity => exact prior g after (SpellConservation.instruction g after spell (.Damage source slot quantity) first second failed effect)
  | Draw binding quantity => exact prior g after (SpellConservation.instruction g after spell (.Draw binding quantity) first second failed effect)
  | Modify slot change => exact prior g after (SpellConservation.instruction g after spell (.Modify slot change) first second failed effect)
  | AddCounters slot quantity => exact prior g after (SpellConservation.instruction g after spell (.AddCounters slot quantity) first second failed effect)
  | CreateTokens binding definition quantity => exact prior g after (SpellConservation.instruction g after spell (.CreateTokens binding definition quantity) first second failed effect)
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      rw [same]; exact unchanged g
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]; exact unchanged g
      | Creature id =>
        have hit : SharedDestroy.Destroyed g id after := by simpa only [choice] using effect.2
        exact destroy g after id hit

theorem trans (g middle after : Game) (first : Conserved g middle) (second : Conserved middle after) :
    Conserved g after := by
  refine ⟨?_,fun i => (second.2 i).trans (first.2 i)⟩
  unfold Frame at *
  rw [second.1,first.1]

theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Sequenced g after spell program first second failed) :
    Conserved g after := by
  obtain ⟨middle,failedHead,head,tail⟩ := effect
  have one := instruction g middle spell program.first first second failedHead head
  cases ht : program.second with
  | none =>
    simp only [ht] at tail
    rw [tail.1]
    exact one
  | some instr =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,he⟩ := tail
    exact trans g middle after one (instruction middle after spell instr first second failedNext next)

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Executed g after spell program first second failed) :
    Conserved g after := by
  unfold SharedProgram.Executed at effect
  split_ifs at effect
  · exact sequenced g after spell program first second failed effect
  · rw [effect.1]
    exact unchanged g

#print axioms executed
end SharedConservation
