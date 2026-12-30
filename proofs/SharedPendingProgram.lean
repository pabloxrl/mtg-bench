import SharedTriggerRegistry
import SharedRegisteredProgram
import SpellConservation

open Aeneas Aeneas.Std mtg_engine
namespace SharedPendingProgram
open SharedTriggerRegistry

theorem destroyed (g after : Game) (id : U8)
    (effect : SharedDestroy.Destroyed g id after) (before : Pending g)
    (registered : SharedBoardRegistry.Registered g) : Pending after := by
  have entries (player : Player) (ps : List Permanent)
      (cards : ∀ p ∈ ps, p.card.val < 60) :
      ∀ entry ∈ SharedDestroyScan.entries id player ps, Captured entry := by
    intro entry member
    obtain ⟨p,hp,member⟩ := List.mem_flatMap.mp member
    split at member
    · exact emitted p.card (cards p hp) player p.id .Dies entry member
    · simp at member
  obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,pending,rfl⟩ := effect
  intro entry member
  rw [pending] at member
  rcases List.mem_append.mp member with member | added
  · rcases List.mem_append.mp member with old | added
    · exact before entry old
    · exact entries .One _ (registered 0) entry added
  · exact entries .Two _ (registered 1) entry added

theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instruction first second failed after)
    (before : Pending g) (registered : SharedBoardRegistry.Registered g) : Pending after := by
  cases instruction with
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
        exact destroyed g after id (by simpa only [choice] using effect.2) before registered
  | Damage source slot quantity =>
    have frame := (SpellConservation.instruction g after spell (.Damage source slot quantity) first second failed effect).1
    rw [frame]
    exact before
  | Draw binding quantity =>
    have frame := (SpellConservation.instruction g after spell (.Draw binding quantity) first second failed effect).1
    rw [frame]
    exact before
  | Modify slot change =>
    have frame := (SpellConservation.instruction g after spell (.Modify slot change) first second failed effect).1
    rw [frame]
    exact before
  | AddCounters slot quantity =>
    have frame := (SpellConservation.instruction g after spell (.AddCounters slot quantity) first second failed effect).1
    rw [frame]
    exact before
  | CreateTokens binding definition quantity =>
    have frame := (SpellConservation.instruction g after spell (.CreateTokens binding definition quantity) first second failed effect).1
    rw [frame]
    exact before

theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Sequenced g after spell program first second failed)
    (before : Pending g) (registered : SharedBoardRegistry.Registered g)
    (origin : spell.card.val < 60) : Pending after := by
  obtain ⟨middle,failedHead,head,tail⟩ := effect
  have one := instruction g middle spell program.first first second failedHead head before registered
  cases ht : program.second with
  | none => simp only [ht] at tail; rw [tail.1]; exact one
  | some next =>
    simp only [ht] at tail
    obtain ⟨failedNext,effectNext,combined⟩ := tail
    exact instruction middle after spell next first second failedNext effectNext one
      (SharedBoardRegistry.instruction g middle spell program.first first second failedHead head registered origin)

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Executed g after spell program first second failed)
    (before : Pending g) (registered : SharedBoardRegistry.Registered g)
    (origin : spell.card.val < 60) : Pending after := by
  unfold SharedProgram.Executed at effect
  split_ifs at effect
  · exact sequenced g after spell program first second failed effect before registered origin
  · rw [effect.1]; exact before

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned)
    (before : Pending g) (registered : SharedBoardRegistry.Registered g) : Pending pruned := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  rw [frame]
  exact removal g cleared (Array.repeat 240#usize false) removed before registered

theorem seated (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card)
    (before : Pending g) : Pending {g with seats := SpellPost.seated g spell grave} := before

theorem ordinary_cleanup (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned)
    (before : Pending g) (registered : SharedBoardRegistry.Registered g) : Pending pruned := by
  obtain ⟨grave,added,post⟩ := effect
  exact cleanup _ pruned post before (SharedRegisteredProgram.seated g spell grave registered)

theorem finish (g : Game) (controller : Player) (failed : Bool) (before : Pending g) :
    Pending (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact before

@[step] theorem ability (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (domain : SharedAbilityPost.Composition g spell program)
    (before : Pending g) (registered : SharedBoardRegistry.Registered g) (origin : spell.card.val < 60) :
    spells.Game.resolve_program g spell program ⦃ r => Pending r ⦄ := by
  apply WP.spec_mono (SharedAbilityPost.resolves g spell program source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact finish pruned spell.controller failed (cleanup after pruned post
    (executed g after spell program _ _ failed effects before registered origin)
    (SharedRegisteredProgram.executed g after spell program _ _ failed effects registered origin))

@[step] theorem ordinary (g : Game) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (domain : SharedOrdinaryPost.Composition g spell program)
    (before : Pending g) (registered : SharedBoardRegistry.Registered g) (origin : spell.card.val < 60) :
    spells.Game.resolve_program g spell program ⦃ r => Pending r ⦄ := by
  apply WP.spec_mono (SharedOrdinaryPost.resolves g spell program payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact finish pruned spell.controller failed (ordinary_cleanup after pruned spell post
    (executed g after spell program _ _ failed effects before registered origin)
    (SharedRegisteredProgram.executed g after spell program _ _ failed effects registered origin))

#print axioms instruction
#print axioms ability
#print axioms ordinary
end SharedPendingProgram
