import SharedGlobalDeclarations
import SharedGlobalProgressHelpers
import AdvancedAllocationTargets

open Aeneas Aeneas.Std mtg_engine
namespace SharedDeclarationRank
open SharedGlobal SharedGameRank
noncomputable section
set_option maxHeartbeats 800000

theorem sum_set {α : Type} (xs : List α) (f : α → Nat) (i : Nat) (old fresh : α)
    (selected : xs[i]? = some old) (increment : f fresh = f old + 1) :
    ((xs.set i fresh).map f).sum = (xs.map f).sum + 1 := by
  induction xs generalizing i with
  | nil => simp at selected
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at selected
              subst old
              simp [increment,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    | succ i =>
      have tail := ih i (by simpa using selected)
      simp only [List.set_cons_succ,List.map_cons,List.sum_cons]
      omega

@[step] theorem attack (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (id : U8) (member : Action.Attack id ∈ SharedAttackAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  have geometry := SharedGlobal.geometry decks g before
  have ready := SharedAttackCore.domain (playerDecks decks) g before.state live phase point geometry.combat (before.pending noPriority)
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalDeclarations.attack decks g before live phase point id member)
    (SharedAttackAPI.attack g ready id geometry.combat member))
  rintro r ⟨preserved,ok,index,p,board,cs,hi,selected,identity,hboard,hcs,state⟩ alive
  have after := preserved.2 alive
  have bound := (SharedGlobal.geometry decks r.2 after).combat
  rw [state] at bound ⊢
  refine SharedGlobalProgressHelpers.same g _ ?_ ?_
  · rfl
  have afterPriority : ¬ InteractionInvariant.HasPriority {g with seats := g.seats.set (OpeningTransition.actorIndex g.actor) {InteractionActivation.seat g with board},combat := cs} := noPriority
  simp [decision,noPriority,InteractionInvariant.HasPriority,point,phase]
  simp only [alloc.vec.Vec.length,hcs,List.length_append,List.length_singleton] at bound ⊢
  omega

@[step] theorem block (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (blocker attacker : U8) (member : Action.Block blocker attacker ∈ SharedBlockAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  have ready := SharedGlobalDeclarations.blockDomain decks g before live phase point
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalDeclarations.block decks g before live phase point blocker attacker member)
    (SharedBlockAPI.block g ready blocker attacker member))
  rintro r ⟨preserved,ok,index,c,blocks,assigned,cs,hi,selected,identity,hblocks,amounts,hcs,state⟩ alive
  have after := preserved.2 alive
  have geometry := SharedGlobal.geometry decks r.2 after
  have bound := AdvancedAllocationTargets.sum_map_bound r.2.combat.val (fun c => c.blockers.length) 240 geometry.blockers
  have length := geometry.combat
  have increment := sum_set g.combat.val (fun c => c.blockers.length) index.val c
    {c with blockers := blocks,assigned,blocked := true} selected (by simp [alloc.vec.Vec.length,hblocks])
  rw [state] at bound length ⊢
  refine SharedGlobalProgressHelpers.same g _ ?_ ?_
  · rfl
  simp [decision,InteractionInvariant.HasPriority,point,phase]
  simp only [alloc.vec.Vec.length] at bound length
  rw [hcs] at bound length ⊢
  simp only [alloc.vec.Vec.length] at increment
  omega

#print axioms sum_set
#print axioms attack
#print axioms block
end
end SharedDeclarationRank
