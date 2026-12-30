import SharedTriggerCaptureMenu
import SharedTriggerMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedTriggerOrdered
noncomputable section

def entry (g : Game) (player : Player) (candidates : List Target) (n : Nat) : List Action :=
  match g.triggers.pending.val[n]? with
  | none => []
  | some captured =>
    if captured.source.controller = player then
      let choices := SharedTriggerSelections.choices g (OpeningActions.index n) captured.program
        (ActivatedTargets.selectedList captured.program.targets candidates)
      if choices.isEmpty then [.RemoveUnplaceableTrigger (OpeningActions.index n)] else choices
    else []

def entries (g : Game) (player : Player) (candidates : List Target) (n : Nat) : List Action :=
  (List.range n).flatMap (entry g player candidates)

theorem succ (g : Game) (player : Player) (candidates : List Target) (n : Nat) :
    entries g player candidates (n+1) = entries g player candidates n ++ entry g player candidates n := by
  simp [entries,List.range_succ,List.flatMap_append]

@[step] theorem capture (g : Game) (player : Player) (candidates : alloc.vec.Vec Target)
    (ready : SharedTargets.Ready g) (registry : SharedTriggerRegistry.Pending g)
    (targets : candidates.length ≤ 482) (pending : g.triggers.pending.length ≤ 80) :
    TriggerMenu.captureLoop g player candidates (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = entries g player candidates.val g.triggers.pending.length ⦄ := by
  unfold TriggerMenu.captureLoop triggers.Game.trigger_actions_loop0
  apply loop.spec_decr_nat
    (fun x => g.triggers.pending.length - x.2.val)
    (fun x => x.2.val ≤ g.triggers.pending.length ∧ x.1.length ≤ x.2.val * 483 ∧
      x.1.val = entries g player candidates.val x.2.val)
  · rintro ⟨cur,index⟩ ⟨position,count,ordered⟩
    dsimp only at position count ordered
    have big : 100000 < Usize.max := by scalar_tac
    have indexEq : OpeningActions.index index.val = index := by
      exact OpeningActions.index_val index
    unfold triggers.Game.trigger_actions_loop0.body triggers.Batch.impl.pending
    simp only [bind_ok]
    by_cases next : index.val < g.triggers.pending.length
    · have htest : index < Slice.len (alloc.vec.Vec.deref g.triggers.pending) := by simpa [Slice.len,alloc.vec.Vec.deref,alloc.vec.Vec.length] using next
      simp only [htest,↓reduceIte]
      step as ⟨captured,lookup⟩
      simp only [alloc.vec.Vec.deref,Slice.from_val] at lookup
      have member : captured ∈ g.triggers.pending.val := by rw [lookup]; exact List.getElem_mem _
      have selectedEntry : g.triggers.pending.val[index.val]? = some captured := by
        rw [lookup]; exact List.getElem?_eq_getElem next
      have comparison : Player.Insts.CoreCmpPartialEqPlayer.eq captured.source.controller player =
          .ok (decide (captured.source.controller = player)) := by
        cases captured.source.controller <;> cases player <;>
          simp [Player.Insts.CoreCmpPartialEqPlayer.eq,Player.read_discriminant]
      rw [comparison]
      simp only [bind_ok,decide_eq_true_eq]
      by_cases controller : captured.source.controller = player
      · simp only [controller,↓reduceIte,bind_ok]
        step with ActivatedTargets.selected (alloc.vec.Vec.deref candidates) captured.program.targets
          (SharedTriggerShape.captured captured (registry captured member)) (by simpa [alloc.vec.Vec.deref] using (show candidates.length < Usize.max by omega)) as ⟨selections,selected⟩
        have bound : selections.length ≤ 482 := by
          rw [alloc.vec.Vec.length,selected]
          exact SharedTriggerShape.count _ _ (by simpa [alloc.vec.Vec.deref] using targets)
        have selection := SharedTriggerSelections.refines g index captured.program selections cur ready
          (by scalar_tac)
        unfold TriggerMenu.selectionLoop at selection
        step with selection as ⟨output,found,choices,seen⟩
        have outputBound : output.length ≤ cur.length + 482 := by
          have b := SharedTriggerSelections.bound g index captured.program selections.val
          have len := congrArg List.length choices
          simp only [List.length_append] at len
          change output.val.length ≤ cur.val.length + 482
          change selections.val.length ≤ 482 at bound
          omega
        have entryEq : entry g player candidates.val index.val =
            if (SharedTriggerSelections.choices g index captured.program selections.val).isEmpty then
              [.RemoveUnplaceableTrigger index] else SharedTriggerSelections.choices g index captured.program selections.val := by
          simp only [entry,selectedEntry,controller,↓reduceIte,indexEq,selected,alloc.vec.Vec.deref,Slice.from_val]
        split_ifs with hasChoice
        · step as ⟨inc,increment⟩
          refine ⟨by scalar_tac,by scalar_tac,?_,by scalar_tac⟩
          have nonempty : (SharedTriggerSelections.choices g index captured.program selections.val).isEmpty = false := by
            rw [seen] at hasChoice
            simpa using hasChoice
          simpa only [increment,succ,entryEq,nonempty,Bool.false_eq_true,↓reduceIte,ordered] using choices
        · step as ⟨pushed,push⟩
          step as ⟨inc,increment⟩
          refine ⟨by scalar_tac,?_,?_,by scalar_tac⟩
          · have len := congrArg List.length push
            simp only [List.length_append,List.length_singleton] at len
            scalar_tac
          · have empty : SharedTriggerSelections.choices g index captured.program selections.val = [] := by
              rw [seen] at hasChoice
              simpa using hasChoice
            simpa only [increment,succ,entryEq,empty,List.isEmpty_nil,↓reduceIte,choices,empty,List.append_nil,ordered] using push
      · simp only [controller,↓reduceIte]
        step as ⟨inc,increment⟩
        refine ⟨by scalar_tac,by scalar_tac,?_,by scalar_tac⟩
        simpa [increment,succ,entry,selectedEntry,controller] using ordered
    · have htest : ¬index < Slice.len (alloc.vec.Vec.deref g.triggers.pending) := by simpa [Slice.len,alloc.vec.Vec.deref,alloc.vec.Vec.length] using next
      simp only [htest,↓reduceIte,WP.spec_ok]
      have last : index.val = g.triggers.pending.length := by omega
      simpa only [last] using ordered
  · simp [alloc.vec.Vec.new,entries]

/-- Complete ordered trigger choices: captured-batch order, current target
pool order and an explicit removal choice only when no legal target exists. -/
def actions (g : Game) (player : Player) : List Action :=
  entries g player (InteractionTargetPool.targets g) g.triggers.pending.length ++ [.Concede]

@[step] theorem game (g : Game) (player : Player)
    (owner : triggers.Batch.actor g.triggers = .ok (some player))
    (ready : SharedTargets.Ready g) (registry : SharedTriggerRegistry.Pending g)
    (pending : g.triggers.pending.length ≤ 80) :
    triggers.Game.trigger_actions g ⦃ r => r.val = actions g player ⦄ := by
  unfold triggers.Game.trigger_actions
  rw [owner]
  simp only [bind_ok]
  step with SharedTargetPool.game_catalog_refines g ready.bound ready.cards as ⟨candidates,targets⟩
  have bound : candidates.length ≤ 482 := by
    rw [alloc.vec.Vec.length,targets]
    exact SharedTargetPool.targets_bound g ready.bound
  have checked := WP.spec_and (capture g player candidates ready registry bound pending)
    (SharedTriggerCaptureMenu.refines g player candidates ready registry bound pending)
  unfold TriggerMenu.captureLoop at checked
  step with checked as ⟨available,ordered,count,owned⟩
  have big : 38641 < Usize.max := by scalar_tac
  step as ⟨result,appended⟩
  simpa only [actions,ordered,targets] using appended

@[step] theorem legal (decks : Player → cards.Deck) (g : Game)
    (before : SharedStateCore.Core decks g) (live : g.outcome = none)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor)) :
    Game.legal_actions g ⦃ r => r.val = actions g g.actor ⦄ := by
  have boards := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have ready : SharedTargets.Ready g := by
    refine ⟨boards,before.board,?_⟩
    intro i
    fin_cases i
    · exact InteractionIdentity.board_unique g before.resources.1 .One
    · exact InteractionIdentity.board_unique g before.resources.1 .Two
  have pending : g.triggers.pending.length ≤ 80 := by
    have bound := before.events
    simp only [EventCapacity.Budget,EventCapacity.remaining] at bound
    omega
  unfold Game.legal_actions
  simp only [live,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte,owner,
    bind_ok,Option.isSome_some]
  exact game g g.actor owner ready before.pending pending

#print axioms capture
#print axioms game
#print axioms legal
end
end SharedTriggerOrdered
