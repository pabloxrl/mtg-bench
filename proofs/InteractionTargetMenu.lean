import InteractionCasting

open Aeneas Aeneas.Std mtg_engine

namespace InteractionTargetMenu
open OpeningActions

def seconds (hand : Usize) (payment : interaction.ManaPool) (first : Target)
    (targets : List Target) : List Action :=
  targets.flatMap (fun second => if first = second then [] else
    [.CastTargeted hand payment (.Two first second)])

theorem seconds_bound (hand : Usize) (payment : interaction.ManaPool)
    (first : Target) (targets : List Target) :
    (seconds hand payment first targets).length ≤ targets.length := by
  induction targets with
  | nil => simp [seconds]
  | cons t ts ih =>
    simp only [seconds, List.flatMap_cons, List.length_append, List.length_cons] at *
    split_ifs <;> simp_all <;> omega

theorem seconds_step (hand : Usize) (payment : interaction.ManaPool)
    (first : Target) (targets : List Target) (i : Nat) (hi : i < targets.length) :
    seconds hand payment first (targets.take (i + 1)) =
      seconds hand payment first (targets.take i) ++
        (if first = targets[i] then [] else [.CastTargeted hand payment (.Two first targets[i])]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [seconds, Option.toList_some, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

@[simp] theorem target_ne (a b : Target) :
    core.cmp.PartialEq.ne.trait_default Target.Insts.CoreCmpPartialEqTarget a b =
      .ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, target_eq]

/-- The actual target-choice loop includes every distinct second target in
    source order, preserving prior actions and the supplied payment. -/
@[step] theorem second_choices (actions : alloc.vec.Vec Action) (hand : Usize)
    (payment : interaction.ManaPool) (first : Target) (targets : Slice Target)
    (ha : actions.length + targets.length < Usize.max) (ht : targets.length ≤ 82) :
    add_second_choices actions hand payment first targets ⦃ r =>
      r.val = actions.val ++ seconds hand payment first targets.val ⦄ := by
  unfold add_second_choices add_second_choices_loop
  apply loop.spec_decr_nat
    (fun x => targets.length - x.2.val)
    (fun x => x.2.val ≤ targets.length ∧
      x.1.val = actions.val ++ seconds hand payment first (targets.val.take x.2.val))
  · rintro ⟨cur, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hb : cur.length ≤ actions.length + i.val := by
      change cur.val.length ≤ actions.val.length + i.val
      rw [he, List.length_append]
      have := (seconds_bound hand payment first (targets.val.take i.val)).trans (List.length_take_le _ _)
      omega
    unfold add_second_choices_loop.body
    by_cases hlt : i < Slice.len targets
    · have hidx : i.val < targets.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨second, hs⟩
      rw [target_ne]
      simp only [bind_ok]
      by_cases h : first = second
      · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [b2_post, seconds_step hand payment second _ _ hidx, ← hs]
        simpa [h] using he
      · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte]
        step as ⟨next, hn⟩
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [b2_post, seconds_step hand payment first _ _ hidx, ← hs]
        simpa [h, he, List.append_assoc] using hn
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = targets.length := by scalar_tac
      simpa [hend] using he
  · simp [seconds]

def choices (hand : Usize) (payment : interaction.ManaPool) (two : Bool)
    (targets firsts : List Target) : List Action :=
  firsts.flatMap (fun first => if two then seconds hand payment first targets
    else [.CastTargeted hand payment (.One first)])

theorem choices_bound (hand : Usize) (payment : interaction.ManaPool) (two : Bool)
    (targets firsts : List Target) (ht : targets.length ≤ 82) :
    (choices hand payment two targets firsts).length ≤ firsts.length * 83 := by
  induction firsts with
  | nil => simp [choices]
  | cons f fs ih =>
    have hb := seconds_bound hand payment f targets
    simp only [choices, List.flatMap_cons, List.length_append, List.length_cons] at *
    cases two <;> simp_all <;> omega

theorem choices_step (hand : Usize) (payment : interaction.ManaPool) (two : Bool)
    (targets : List Target) (i : Nat) (hi : i < targets.length) :
    choices hand payment two targets (targets.take (i + 1)) =
      choices hand payment two targets (targets.take i) ++
        (if two then seconds hand payment targets[i] targets
         else [.CastTargeted hand payment (.One targets[i])]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [choices, Option.toList_some, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

@[step] theorem target_choices (actions : alloc.vec.Vec Action) (hand : Usize)
    (payment : interaction.ManaPool) (two : Bool) (targets : Slice Target)
    (ha : actions.length + targets.length * 83 < Usize.max) (ht : targets.length ≤ 82) :
    add_target_choices actions hand payment two targets ⦃ r =>
      r.val = actions.val ++ choices hand payment two targets.val targets.val ⦄ := by
  unfold add_target_choices add_target_choices_loop
  apply loop.spec_decr_nat
    (fun x => targets.length - x.2.val)
    (fun x => x.2.val ≤ targets.length ∧
      x.1.val = actions.val ++ choices hand payment two targets.val (targets.val.take x.2.val))
  · rintro ⟨cur, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hb : cur.length ≤ actions.length + i.val * 83 := by
      change cur.val.length ≤ actions.val.length + i.val * 83
      rw [he, List.length_append]
      have h := choices_bound hand payment two targets.val (targets.val.take i.val) ht
      have hl := List.length_take_le i.val targets.val
      omega
    unfold add_target_choices_loop.body
    by_cases hlt : i < Slice.len targets
    · have hidx : i.val < targets.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨first, hf⟩
      cases two with
      | true =>
        simp only [↓reduceIte]
        step with second_choices cur hand payment first targets (by scalar_tac) ht as ⟨next, hn⟩
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [a1_post, choices_step hand payment true _ _ hidx, ← hf]
        simpa [he, List.append_assoc] using hn
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨next, hn⟩
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [a1_post, choices_step hand payment false _ _ hidx, ← hf]
        simpa [he, List.append_assoc] using hn
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = targets.length := by scalar_tac
      simpa [hend] using he
  · simp [choices]

theorem seconds_member (hand : Usize) (payment : interaction.ManaPool)
    (first : Target) (targets : List Target) (action : Action) :
    action ∈ seconds hand payment first targets ↔
      ∃ second ∈ targets, first ≠ second ∧ action = .CastTargeted hand payment (.Two first second) := by
  induction targets with
  | nil => simp [seconds]
  | cons t ts ih =>
    change action ∈ (if first = t then [] else [.CastTargeted hand payment (.Two first t)]) ++
      seconds hand payment first ts ↔ _
    by_cases h : first = t
    · simpa [h] using ih
    · simp [h, ih]

theorem choices_member (hand : Usize) (payment : interaction.ManaPool) (two : Bool)
    (targets : List Target) (action : Action) :
    action ∈ choices hand payment two targets targets ↔
      ∃ first ∈ targets,
        if two then ∃ second ∈ targets, first ≠ second ∧
          action = .CastTargeted hand payment (.Two first second)
        else action = .CastTargeted hand payment (.One first) := by
  simp only [choices, List.mem_flatMap]
  cases two <;> simp [seconds_member]

end InteractionTargetMenu
