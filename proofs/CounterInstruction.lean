import CounterScan
open Aeneas Aeneas.Std mtg_engine
namespace CounterInstruction
open CounterScan

def selectedTarget (slot : spells.TargetSlot) (targets : Targets) : Option Target :=
  match slot, targets with
  | .First, .One a | .First, .Two a _ => some a
  | .Second, .Two _ b => some b
  | _, _ => none

@[simp] theorem target_slot_refines (slot : spells.TargetSlot) (targets : Targets) :
    spells.TargetSlot.select slot targets = .ok (selectedTarget slot targets) := by
  cases slot <;> cases targets <;> rfl

def ModifiedGame (g r : Game) (amount : U16) (id : U8) : Prop :=
  ∃ (board0 board1 : alloc.vec.Vec Permanent),
    BoardResult g.seats.val[0].board board0 amount id ∧
    BoardResult g.seats.val[1].board board1 amount id ∧
    r = withBoard (withBoard g 0#usize (by decide) board0) 1#usize (by decide) board1

@[step] theorem instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (amount : U16) (first second : Bool) (id : U8)
    (valid : (match slot with | .First => first | .Second => second) = true)
    (target : selectedTarget slot spell.targets = some (.Creature id))
    (hs : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id = id → Safe amount p) :
    spells.Game.execute_instruction g spell (.AddCounters slot (.Fixed amount)) first second ⦃ r =>
      r.1 = false ∧ ModifiedGame g r.2 amount id ⦄ := by
  cases slot <;>
    simp only [spells.Game.execute_instruction,valid,bind_ok,↓reduceIte,
      target_slot_refines,target]
  all_goals
    step with both_seats g amount id hs as ⟨after,board0,board1,h0,h1,he⟩
    exact ⟨board0,board1,h0,h1,he⟩

@[simp] theorem illegal_instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (amount : U16) (first second : Bool)
    (invalid : (match slot with | .First => first | .Second => second) = false) :
    spells.Game.execute_instruction g spell (.AddCounters slot (.Fixed amount)) first second = .ok (false,g) := by
  cases slot <;> simp [spells.Game.execute_instruction,invalid]


/-- The scan preserves every physical card handle and object identity. -/
theorem board_cards (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8)
    (h : BoardResult before after amount id) :
    after.val.map Permanent.card = before.val.map Permanent.card := by
  have cards := congrArg (List.map (fun x : Permanent × Nat => x.1.card)) h
  simpa [BoardResult, List.map_map, Function.comp_def, view, changed, apply_ite] using cards

theorem board_ids (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8)
    (h : BoardResult before after amount id) :
    after.val.map Permanent.id = before.val.map Permanent.id := by
  have ids := congrArg (List.map (fun x : Permanent × Nat => x.1.id)) h
  simpa [BoardResult, List.map_map, Function.comp_def, view, changed, apply_ite] using ids

/-- Exact aggregate growth, including duplicate identities if the caller has
not yet established identity uniqueness. No fixed physical-deck bound is used. -/
theorem sum_change (ps : List Permanent) (amount : U16) (id : U8) :
    ((ps.map (fun p => if p.id = id then changed amount p else view p)).map Prod.snd).sum =
      (ps.map (fun p => p.plus_one_counters.val)).sum +
        amount.val * (ps.countP (fun p => p.id == id)) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases hit : p.id = id
    · simp [hit, changed, view, ih, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    · simp [hit, changed, view, ih, Nat.add_assoc]

theorem board_sum (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8)
    (h : BoardResult before after amount id) :
    (after.val.map (fun p => p.plus_one_counters.val)).sum =
      (before.val.map (fun p => p.plus_one_counters.val)).sum +
        amount.val * (before.val.countP (fun p => p.id == id)) := by
  have counts := congrArg (fun xs : List (Permanent × Nat) => (xs.map Prod.snd).sum) h
  rw [sum_change] at counts
  simpa [List.map_map, Function.comp_def, view] using counts

#print axioms instruction
#print axioms illegal_instruction
#print axioms board_cards
#print axioms board_ids
#print axioms board_sum
end CounterInstruction
