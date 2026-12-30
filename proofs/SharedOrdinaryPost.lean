import SharedAbilityPost
import SpellPost

open Aeneas Aeneas.Std mtg_engine
namespace SharedOrdinaryPost
open SpellPost (seated)

structure Ready (g : Game) (spell : StackSpell) : Prop where
  cleanup : SharedCleanup.Ready g
  room : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.length < 40

def Post (g : Game) (spell : StackSpell) (pruned : Game) : Prop :=
  ∃ grave, grave.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] ∧
    SharedCleanup.Post {g with seats := seated g spell grave} pruned

theorem seated_ready (g : Game) (spell : StackSpell) (h : Ready g spell)
    (grave : alloc.vec.Vec cards.Card)
    (added : grave.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card]) :
    SharedCleanup.Ready {g with seats := seated g spell grave} := by
  have boards : ∀ i : Fin 2, (seated g spell grave).val[i.val].board = g.seats.val[i.val].board := by
    intro i
    fin_cases i <;> cases controller : spell.controller <;>
      simp [seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]
  have graves : ∀ i : Fin 2, (seated g spell grave).val[i.val].graveyard.length ≤ 40 := by
    have zero := h.cleanup.deaths.graves 0
    have one := h.cleanup.deaths.graves 1
    change g.seats.val[0].graveyard.val.length ≤ 40 at zero
    change g.seats.val[1].graveyard.val.length ≤ 40 at one
    have room := h.room
    intro i
    fin_cases i <;> cases controller : spell.controller <;>
      simp [seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller,
        alloc.vec.Vec.length,added,List.length_append] at room ⊢ <;> omega
  refine ⟨⟨?_,?_,graves,?_,?_,?_⟩,?_,h.cleanup.combat,h.cleanup.blockers⟩
  · change g.triggers.pending.length + (seated g spell grave)[0].board.length +
      (seated g spell grave)[1].board.length < Usize.max
    have b0 : (seated g spell grave)[0].board = g.seats[0].board := boards 0
    have b1 : (seated g spell grave)[1].board = g.seats[1].board := boards 1
    rw [b0,b1]
    exact h.cleanup.deaths.room
  · intro i; simpa only [boards i] using h.cleanup.deaths.boards i
  · intro i; simpa only [boards i] using h.cleanup.deaths.cards i
  · intro i; simpa only [boards i] using h.cleanup.deaths.identities i
  · intro i; simpa only [boards i] using h.cleanup.deaths.toughness i
  · intro i; simpa only [boards i] using h.cleanup.unique i

structure Composition (g : Game) (spell : StackSpell) (program : spells.Program) : Prop where
  targets : SharedTargets.Ready g
  head : SharedInstruction.Ready g spell program.first
  next : ∀ middle failedHead,
    SharedInstruction.Effect g spell program.first
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failedHead middle →
    ∀ instruction, program.second = some instruction → SharedInstruction.Ready middle spell instruction
  post : ∀ after failed,
    SharedProgram.Executed g after spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed → Ready after spell

/-- Actual ordinary resolution appends its physical card once, then captures
and removes deaths and prunes combat. Ability snapshots use SharedAbilityPost. -/
@[step] theorem resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none) (domain : Composition g spell program) :
    spells.Game.resolve_program g spell program ⦃ r =>
      ∃ after failed pruned,
        SharedProgram.Executed g after spell program
          (SpellTargets.slotLegal g program spell.targets .First)
          (SpellTargets.slotLegal g program spell.targets .Second) failed ∧
        Post after spell pruned ∧ r = SpellProgram.finish pruned spell.controller failed ⦄ := by
  obtain ⟨result,he,hex⟩ := InteractionEffects.exact_result _ _ (SharedProgram.effects_refines g spell program
    (SpellTargets.slotLegal g program spell.targets .First)
    (SpellTargets.slotLegal g program spell.targets .Second) domain.head domain.next)
  obtain ⟨after,failed⟩ := result
  have ready := domain.post after failed hex
  have big : 40 ≤ Usize.max := by scalar_tac
  have space := lt_of_lt_of_le ready.room big
  obtain ⟨grave,pushed,added⟩ := InteractionEffects.exact_result _ _
    (alloc.vec.Vec.push_spec (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard spell.card space)
  obtain ⟨cleared,pruned,removal,pruning,post⟩ := SharedCleanup.cleanup
    {after with seats := seated after spell grave} (seated_ready after spell ready grave added)
  step with SharedResolution.ordinary g after spell program ordinary domain.targets failed he
    space grave added cleared pruned ⟨removal,pruning⟩ as ⟨r,result⟩
  exact ⟨after,failed,pruned,hex,⟨grave,added,post⟩,result⟩

#print axioms seated_ready
#print axioms resolves
end SharedOrdinaryPost
