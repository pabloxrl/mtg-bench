import SharedProgramCredits
import SharedOrdinaryPost
import CounterCreditRemoval

open Aeneas Aeneas.Std mtg_engine
namespace SharedPostResources
noncomputable section

def Bundle (g : Game) : Prop :=
  InteractionIdentity.Fresh g ∧ TokenCapacity.Budget g ∧ CounterCapacity.Budget g

theorem removed (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) (before : Bundle g) : Bundle after := by
  have alloc := TriggerDeathRemoval.credits g after dt effect
  have count := CounterCreditRemoval.credits g after dt effect
  have budgets : TokenCapacity.Budget after ∧ CounterCapacity.Budget after := by
    constructor
    · simpa only [TokenCapacity.Budget,alloc.1,alloc.2] using before.2.1
    · have h := before.2.2
      unfold CounterCapacity.Budget at h ⊢
      omega
  refine ⟨?_,budgets⟩
  apply InteractionIdentity.retained g after before.1 alloc.2
  obtain ⟨batch,s0,s1,pending,h0,h1,rfl⟩ := effect
  have sub0 := (AdvancedDeaths.survivors_sublist dt g.seats[0].board.val).map (fun p => p.id.val)
  have sub1 := (AdvancedDeaths.survivors_sublist dt g.seats[1].board.val).map (fun p => p.id.val)
  rw [← h0.2.2.2.2] at sub0
  rw [← h1.2.2.2.2] at sub1
  simpa [InteractionIdentity.ids,Array.set_val_eq] using sub0.append sub1

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned) (before : Bundle g) : Bundle pruned := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  have result := SharedPostResources.removed g cleared (Array.repeat 240#usize false) removed before
  rw [frame]
  exact ⟨⟨result.1.below,result.1.unique⟩,result.2⟩

theorem seated (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card)
    (before : Bundle g) : Bundle {g with seats := SpellPost.seated g spell grave} := by
  have ids : InteractionIdentity.ids {g with seats := SpellPost.seated g spell grave} = InteractionIdentity.ids g := by
    cases controller : spell.controller <;>
      simp [InteractionIdentity.ids,SpellPost.seated,OpeningTransition.actorIndex,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [ids] using before.1.below
  · simpa only [ids] using before.1.unique
  · cases controller : spell.controller <;>
      simpa [TokenCapacity.Budget,TokenCapacity.remaining,TokenCapacity.seat,
        CounterCapacity.Budget,CounterCapacity.used,CounterCapacity.remaining,CounterCapacity.seat,
        SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] using before.2

theorem ordinary_cleanup (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) (before : Bundle g) : Bundle pruned := by
  obtain ⟨grave,added,post⟩ := effect
  exact cleanup _ pruned post (seated g spell grave before)

theorem finish (g : Game) (controller : Player) (failed : Bool) (before : Bundle g) :
    Bundle (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨⟨before.1.below,before.1.unique⟩,before.2⟩

/-- Actual captured-program resolution preserves initialized resource and
identity invariants from its popped program reservation and semantic domain. -/
@[step] theorem ability (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (domain : SharedAbilityPost.Composition g spell program)
    (fresh : InteractionIdentity.Fresh g)
    (reserved : SharedInstructionCredits.Reserved g (TokenCapacity.program program) (CounterCapacity.program program)) :
    spells.Game.resolve_program g spell program ⦃ r => Bundle r ⦄ := by
  apply WP.spec_mono (SharedAbilityPost.resolves g spell program source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have allocated := SharedProgramCredits.budgets g after spell program _ _ failed effects fresh reserved
  rw [state]
  exact finish pruned spell.controller failed (cleanup after pruned post allocated)

/-- Ordinary program resolution preserves the same resources while appending
exactly its physical card to its controller's graveyard. -/
@[step] theorem ordinary (g : Game) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (domain : SharedOrdinaryPost.Composition g spell program)
    (fresh : InteractionIdentity.Fresh g)
    (reserved : SharedInstructionCredits.Reserved g (TokenCapacity.program program) (CounterCapacity.program program)) :
    spells.Game.resolve_program g spell program ⦃ r => Bundle r ⦄ := by
  apply WP.spec_mono (SharedOrdinaryPost.resolves g spell program payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have allocated := SharedProgramCredits.budgets g after spell program _ _ failed effects fresh reserved
  rw [state]
  exact finish pruned spell.controller failed (ordinary_cleanup after pruned spell post allocated)

#print axioms ability
#print axioms ordinary
end
end SharedPostResources
