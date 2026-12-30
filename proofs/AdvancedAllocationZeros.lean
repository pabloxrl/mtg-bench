import Composition
import AdvancedAllocationComplete

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationZeros

def ZeroFace (g : Game) : Prop := ∀ c ∈ g.combat.val, c.assigned_player.val = 0

theorem entries {g r cs} (entries : r.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries g cs) : ZeroFace r := by
  intro c member
  have mapped : TwoDeck.combat c ∈ r.combat.val.map TwoDeck.combat := List.mem_map.mpr ⟨c,member,rfl⟩
  rw [entries] at mapped
  obtain ⟨old,_,same⟩ := List.mem_map.mp mapped
  have face := congrArg TwoDeck.Combat.assignedPlayer same
  exact face.symm

theorem pruned {g r} (h : AdvancedAdvance.Pruned g r) : ZeroFace r := entries h.2

theorem finished (g : Game) : ZeroFace (InteractionCombatAdvance.finished g) := by
  intro c member
  simp [InteractionCombatAdvance.finished,alloc.vec.Vec.new] at member

theorem advance {g r} (zero : ZeroFace g) (transition : AdvancedAdvance.Transition g r) : ZeroFace r := by
  cases transition with
  | pending => exact zero
  | terminal => exact finished _
  | normal resolved pruned hn effect live normal frame retained => exact entries retained
  | early resolved pruned hn effect live first frame retained => exact entries retained

theorem advance_priority {g r} (phase : g.phase = .Damage) (point : g.priority_point = none)
    (transition : AdvancedAdvance.Transition g r) (priority : InteractionInvariant.HasPriority r) : ZeroFace r := by
  cases transition with
  | pending => simp [InteractionInvariant.HasPriority,phase,point] at priority
  | terminal => exact finished _
  | normal resolved pruned hn effect live normal frame retained => exact entries retained
  | early resolved pruned hn effect live first frame retained => exact entries retained

theorem cleanup {g r} (zero : ZeroFace g) (effect : TurnCleanup.Effect g r) : ZeroFace r := by
  unfold TurnCleanup.Effect InteractionCleanup.Effect at effect
  split at effect
  · rw [effect]; exact zero
  · obtain ⟨s0,s1,next,turn,_,_,_,_,frame⟩ := effect
    rw [frame]; exact zero

theorem program_finish {g spell failed} (zero : ZeroFace g) : ZeroFace (SpellProgram.finish g spell failed) := by
  unfold SpellProgram.finish
  dsimp only
  split_ifs <;> exact zero

theorem resolution {g r spell} (zero : ZeroFace g)
    (effect : ActivatedResolveEffect.Effect g spell r) : ZeroFace r := by
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨source,program⟩ := captured
    simp only [ActivatedResolveEffect.Effect,payload] at effect
    obtain ⟨after,pruned,failed,_,post,rfl⟩ := effect
    obtain ⟨_,_,_,_,_,retained⟩ := post
    exact program_finish (entries retained)
  | none =>
    simp only [ActivatedResolveEffect.Effect,payload] at effect
    rcases effect with ⟨_,_,creature⟩ | ⟨first,second,after,pruned,ability,damage,post,frame⟩ | ⟨program,after,pruned,failed,ability,effect,post,frame⟩
    · obtain ⟨board,next,number,cards,frame⟩ := creature
      rw [frame]; exact zero
    · obtain ⟨grave,s0,s1,cards,zero',one',frame',retained⟩ := post
      have cleared : ZeroFace pruned := entries retained
      rw [frame]
      unfold InteractionDamageResolution.finish
      split_ifs <;> exact cleared
    · have cleared : ZeroFace pruned := entries (SpellPostFacts.post after pruned spell post).combat
      rw [frame]
      exact program_finish cleared

theorem resolved {g r} (zero : ZeroFace g) (effect : ActivatedPassEffect.Resolved g r) : ZeroFace r := by
  obtain ⟨rest,spell,after,stack,resolves,frame⟩ := effect
  rw [frame]
  change ZeroFace after
  apply resolution _ resolves
  exact zero

theorem raw_boundary {g r} (zero : ZeroFace g) (effect : ActivatedBoundaryEffect.Effect g r) : ZeroFace r := by
  cases point : g.priority_point with
  | none =>
    simp only [ActivatedBoundaryEffect.Effect,point] at effect
    split at effect <;> rw [effect] <;> exact zero
  | some p =>
    cases p <;> simp only [ActivatedBoundaryEffect.Effect,point] at effect
    case Upkeep =>
      split at effect
      · rw [effect]; exact zero
      · obtain ⟨drawn,draw,rfl⟩ := effect
        have cleared : ZeroFace drawn := by
          rcases draw with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> exact zero
        split <;> exact cleared
    case Draw | BeginningCombat | AfterDamage => rw [effect]; exact zero
    case AfterAttackers => split at effect <;> rw [effect] <;> exact zero
    case AfterBlockers =>
      obtain ⟨initial,_,frame,transition⟩ := effect
      apply advance _ transition
      rw [frame]; exact zero
    case AfterFirstDamage =>
      apply advance _ effect
      exact zero
    case EndCombat =>
      rw [effect]
      intro c member
      simp [alloc.vec.Vec.new] at member
    case EndStep =>
      apply cleanup _ effect
      exact zero

theorem boundary {g r} (zero : ZeroFace g) (effect : ActivatedPassEffect.Boundary g r) : ZeroFace r := by
  obtain ⟨pool,_,effect⟩ := effect
  apply raw_boundary _ effect
  exact zero

theorem pass {g r} (zero : ZeroFace g) (effect : ActivatedPassEffect.Effect g r) : ZeroFace r := by
  unfold ActivatedPassEffect.Effect at effect
  split at effect
  · split at effect
    · exact boundary zero effect
    · exact resolved zero effect
  · rw [effect]; exact zero

def Ordinary : Action → Prop
  | .Assign _ _ | .AssignPlayer _ | .Concede => False
  | _ => True

theorem advance_opening (g : Game) : (Mulligan.advanceGame g).combat = g.combat := by
  unfold Mulligan.advanceGame
  split_ifs <;> rfl

theorem declaration_combat {g r m} (effect : OpeningTransition.DeclarationEffect g m r) : r.combat = g.combat := by
  unfold OpeningTransition.DeclarationEffect at effect
  dsimp only at effect
  split at effect
  · rw [effect]; rfl
  · obtain ⟨ss,rr,kk,mm,bb,_,rfl⟩ := effect
    exact advance_opening _

theorem ordinary {g a r} (zero : ZeroFace g) (kind : Ordinary a)
    (effect : Composition.Effect g a r) : ZeroFace r := by
  cases a with
  | PlaceTrigger _ _ | RemoveUnplaceableTrigger _ => exact False.elim effect
  | Assign _ _ | AssignPlayer _ | Concede => contradiction
  | Keep | Mulligan => intro c member; rw [declaration_combat effect.1] at member; exact zero c member
  | Bottom i =>
    obtain ⟨hand,library,b,_,_,_,rfl⟩ := effect
    intro c member; rw [advance_opening] at member; exact zero c member
  | PlayLand i =>
    obtain ⟨_,_,hand,board,next,_,_,_,rfl⟩ := effect
    exact zero
  | CastPaid i payment | CastTargeted i payment targets =>
    obtain ⟨hand,stack,next,_,_,_,_,rfl⟩ := effect
    exact zero
  | Activate id payment targets =>
    obtain ⟨p,ability,paid,index,stack,_,_,_,_,_,_,_,rfl⟩ := effect
    exact zero
  | ActivateMana id =>
    obtain ⟨n,source,next,_,_,_,_,rfl⟩ := effect
    exact zero
  | Pass => exact pass zero effect
  | FinishAttacks | FinishBlocks => rw [effect]; exact zero
  | Attack id =>
    obtain ⟨n,p,board,combat,_,_,_,_,cards,rfl⟩ := effect
    intro c member
    change c ∈ combat.val at member
    rw [cards] at member
    rcases List.mem_append.mp member with member | member
    · exact zero c member
    · simp only [List.mem_singleton] at member
      rw [member]; rfl
  | Block blocker attacker =>
    obtain ⟨n,c,blockers,assigned,combat,_,member,_,_,_,cards,rfl⟩ := effect
    intro d belongs
    change d ∈ combat.val at belongs
    rw [cards] at belongs
    rcases List.mem_or_eq_of_mem_set belongs with belongs | rfl
    · exact zero d belongs
    · exact zero c (List.mem_of_getElem? member)
  | Discard i =>
    obtain ⟨hand,grave,_,_,effect⟩ := effect
    apply cleanup _ effect
    exact zero

end AdvancedAllocationZeros
