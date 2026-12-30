import TriggerPlacement

open Aeneas Aeneas.Std mtg_engine
namespace TriggerMenu

/-- A successful result of a decreasing extracted loop preserves any invariant
    established by its actual body. Failure is not treated as successful execution. -/
theorem loop_success {α β : Type} (body : α → Result (ControlFlow α β))
    (measure : α → Nat) (inv : α → Prop) (post : β → Prop)
    (next : ∀ x y, inv x → body x = .ok (.cont y) → inv y ∧ measure y < measure x)
    (done : ∀ x y, inv x → body x = .ok (.done y) → post y)
    (x : α) (hx : inv x) (y : β) (result : loop body x = .ok y) : post y := by
  generalize hm : measure x = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    rw [loop] at result
    cases hb : body x using Result.cases with
    | ret value =>
      rw [hb] at result
      simp only [bind_ok] at result
      cases value with
      | cont state =>
        obtain ⟨valid,smaller⟩ := next x state hx hb
        exact ih (measure state) (by omega) state valid y result rfl
      | done value =>
        have same : value = y := by simpa using result
        subst y
        exact done x value hx hb
    | vis effect continuation => simp [hb] at result
    | div => simp [hb] at result

 theorem bind_success {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (result : (do let x ← m; f x) = .ok y) :
    ∃ x, m = .ok x ∧ f x = .ok y := by
  cases hm : m using Result.cases <;> simp_all

 theorem push_success (actions result : alloc.vec.Vec Action) (action : Action)
    (success : actions.push action = .ok result) :
    result.val = actions.val ++ [action] := by
  unfold alloc.vec.Vec.push at success
  dsimp only at success
  split at success <;> simp_all
  rw [← success]
  exact alloc.vec.Vec.from_val _ _

/-- The only choices permitted while a captured batch awaits placement. -/
def PlacementChoice : Action → Prop
  | .PlaceTrigger _ _ | .RemoveUnplaceableTrigger _ | .Concede => True
  | _ => False

def PlacementMenu (actions : alloc.vec.Vec Action) : Prop :=
  ∀ action ∈ actions.val, PlacementChoice action

 theorem push_placement (actions result : alloc.vec.Vec Action) (action : Action)
    (valid : PlacementMenu actions) (choice : PlacementChoice action)
    (success : actions.push action = .ok result) : PlacementMenu result := by
  have appended := push_success actions result action success
  intro item member
  rw [appended] at member
  rcases List.mem_append.mp member with old | added
  · exact valid item old
  · simpa only [List.mem_singleton.mp added] using choice


def selectionBody (g : Game) (index : Usize) (program : spells.Program)
    (selections : alloc.vec.Vec Targets) (state : alloc.vec.Vec Action × Bool × Usize) :=
  triggers.Game.trigger_actions_loop0_loop0.body
    g.seats g.active g.actor g.turn g.phase g.rng g.next_id g.land_played
    g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step
    g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
    index program.targets program.condition program.first program.second selections
    state.1 state.2.1 state.2.2

def SelectionResult (selections : alloc.vec.Vec Targets) (j : Usize) :
    ControlFlow (alloc.vec.Vec Action × Bool × Usize) (alloc.vec.Vec Action × Bool) → Prop
  | .done output => PlacementMenu output.1
  | .cont state => PlacementMenu state.1 ∧
      selections.length - state.2.2.val < selections.length - j.val

 theorem selection_body (g : Game) (index : Usize) (program : spells.Program)
    (selections : alloc.vec.Vec Targets) (actions : alloc.vec.Vec Action)
    (found : Bool) (j : Usize) (valid : PlacementMenu actions)
    (result : ControlFlow (alloc.vec.Vec Action × Bool × Usize) (alloc.vec.Vec Action × Bool))
    (success : selectionBody g index program selections (actions,found,j) = .ok result) :
    SelectionResult selections j result := by
  unfold selectionBody triggers.Game.trigger_actions_loop0_loop0.body at success
  dsimp only at success
  by_cases inside : j < alloc.vec.Vec.len selections
  · simp only [inside, ↓reduceIte] at success
    obtain ⟨targets,lookup,success⟩ := bind_success _ _ _ success
    obtain ⟨legal,checked,success⟩ := bind_success _ _ _ success
    obtain ⟨updated,update,success⟩ := bind_success _ _ _ success
    obtain ⟨next,increment,success⟩ := bind_success _ _ _ success
    have bound : j.val + (1#usize).val ≤ Usize.max := by
      have capacity := selections.property
      have hj : j.val < selections.val.length := by scalar_tac
      scalar_tac
    have exactNext := Usize.add_spec (x := j) (y := 1#usize) bound
    rw [increment, WP.spec_ok] at exactNext
    have menu : PlacementMenu updated.1 := by
      cases legal
      · simp only [Bool.false_eq_true, ↓reduceIte] at update
        have equal : (actions,found) = updated := by simpa using update
        rw [← equal]
        exact valid
      · simp only [↓reduceIte] at update
        obtain ⟨appended,push,equal⟩ := bind_success _ _ _ update
        have eq : (appended,true) = updated := by simpa using equal
        rw [← eq]
        exact push_placement actions appended (.PlaceTrigger index targets) valid True.intro push
    have eq : ControlFlow.cont (updated.1,updated.2,next) = result := by simpa using success
    rw [← eq]
    change PlacementMenu updated.1 ∧ _
    refine ⟨menu,?_⟩
    have hj : j.val < selections.val.length := by scalar_tac
    change selections.val.length - next.val < selections.val.length - j.val
    scalar_tac
  · simp only [inside, ↓reduceIte] at success
    have eq : ControlFlow.done (actions,found) = result := by simpa using success
    rw [← eq]
    exact valid


def selectionLoop (g : Game) (index : Usize) (program : spells.Program)
    (selections : alloc.vec.Vec Targets) (actions : alloc.vec.Vec Action) (found : Bool) (j : Usize) :=
  triggers.Game.trigger_actions_loop0_loop0
    g.seats g.active g.actor g.turn g.phase g.rng g.next_id g.land_played
    g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step
    g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
    actions index program.targets program.condition program.first program.second selections found j

 theorem selection_loop (g : Game) (index : Usize) (program : spells.Program)
    (selections : alloc.vec.Vec Targets) (actions : alloc.vec.Vec Action) (found : Bool) (j : Usize)
    (valid : PlacementMenu actions) (output : alloc.vec.Vec Action × Bool)
    (success : selectionLoop g index program selections actions found j = .ok output) :
    PlacementMenu output.1 := by
  apply loop_success (selectionBody g index program selections)
    (fun state => selections.length - state.2.2.val)
    (fun state => PlacementMenu state.1) (fun output => PlacementMenu output.1)
    ?_ ?_ (actions,found,j) valid output success
  · intro state next valid result
    exact selection_body g index program selections state.1 state.2.1 state.2.2 valid (.cont next) result
  · intro state output valid result
    exact selection_body g index program selections state.1 state.2.1 state.2.2 valid (.done output) result


def captureBody (g : Game) (player : Player) (candidates : alloc.vec.Vec Target)
    (state : alloc.vec.Vec Action × Usize) :=
  triggers.Game.trigger_actions_loop0.body
    g.seats g.active g.actor g.turn g.phase g.rng g.next_id g.land_played
    g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step
    g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
    player candidates state.1 state.2

def CaptureResult (g : Game) (index : Usize) :
    ControlFlow (alloc.vec.Vec Action × Usize) (alloc.vec.Vec Action) → Prop
  | .done output => PlacementMenu output
  | .cont state => PlacementMenu state.1 ∧
      g.triggers.pending.length - state.2.val < g.triggers.pending.length - index.val

 theorem capture_body (g : Game) (player : Player) (candidates : alloc.vec.Vec Target)
    (actions : alloc.vec.Vec Action) (index : Usize) (valid : PlacementMenu actions)
    (result : ControlFlow (alloc.vec.Vec Action × Usize) (alloc.vec.Vec Action))
    (success : captureBody g player candidates (actions,index) = .ok result) :
    CaptureResult g index result := by
  unfold captureBody triggers.Game.trigger_actions_loop0.body at success
  simp only [triggers.Batch.impl.pending, bind_ok] at success
  by_cases inside : index < Slice.len (alloc.vec.Vec.deref g.triggers.pending)
  · simp only [inside, ↓reduceIte] at success
    obtain ⟨captured,lookup,success⟩ := bind_success _ _ _ success
    obtain ⟨owns,owner,success⟩ := bind_success _ _ _ success
    have bound : index.val + (1#usize).val ≤ Usize.max := by
      have capacity := g.triggers.pending.property
      have hi : index.val < g.triggers.pending.val.length := by
        simpa [Slice.len, alloc.vec.Vec.deref, alloc.vec.Vec.val] using inside
      scalar_tac
    have increment_checked := Usize.add_spec (x := index) (y := 1#usize) bound
    cases owns
    · simp only [Bool.false_eq_true, ↓reduceIte] at success
      obtain ⟨next,increment,success⟩ := bind_success _ _ _ success
      rw [increment, WP.spec_ok] at increment_checked
      have eq : ControlFlow.cont (actions,next) = result := by simpa using success
      rw [← eq]
      refine ⟨valid,?_⟩
      have hi : index.val < g.triggers.pending.val.length := by
        simpa [Slice.len, alloc.vec.Vec.deref, alloc.vec.Vec.val] using inside
      change g.triggers.pending.val.length - next.val < g.triggers.pending.val.length - index.val
      scalar_tac
    · simp only [↓reduceIte] at success
      obtain ⟨selections,select,success⟩ := bind_success _ _ _ success
      obtain ⟨selected,scan,success⟩ := bind_success _ _ _ success
      have scanned : PlacementMenu selected.1 :=
        selection_loop g index captured.program selections actions false 0#usize valid selected scan
      obtain ⟨updated,update,success⟩ := bind_success _ _ _ success
      have menu : PlacementMenu updated := by
        cases found : selected.2
        · simp only [found, Bool.false_eq_true, ↓reduceIte] at update
          exact push_placement selected.1 updated (.RemoveUnplaceableTrigger index) scanned True.intro update
        · simp only [found, ↓reduceIte] at update
          have eq : selected.1 = updated := by simpa using update
          rw [← eq]
          exact scanned
      obtain ⟨next,increment,success⟩ := bind_success _ _ _ success
      rw [increment, WP.spec_ok] at increment_checked
      have eq : ControlFlow.cont (updated,next) = result := by simpa using success
      rw [← eq]
      refine ⟨menu,?_⟩
      have hi : index.val < g.triggers.pending.val.length := by
        simpa [Slice.len, alloc.vec.Vec.deref, alloc.vec.Vec.val] using inside
      change g.triggers.pending.val.length - next.val < g.triggers.pending.val.length - index.val
      scalar_tac
  · simp only [inside, ↓reduceIte] at success
    have eq : ControlFlow.done actions = result := by simpa using success
    rw [← eq]
    exact valid


def captureLoop (g : Game) (player : Player) (candidates : alloc.vec.Vec Target)
    (actions : alloc.vec.Vec Action) (index : Usize) :=
  triggers.Game.trigger_actions_loop0
    g.seats g.active g.actor g.turn g.phase g.rng g.next_id g.land_played
    g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step
    g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
    actions player candidates index

 theorem capture_loop (g : Game) (player : Player) (candidates : alloc.vec.Vec Target)
    (actions : alloc.vec.Vec Action) (index : Usize) (valid : PlacementMenu actions)
    (output : alloc.vec.Vec Action)
    (success : captureLoop g player candidates actions index = .ok output) : PlacementMenu output := by
  apply loop_success (captureBody g player candidates)
    (fun state => g.triggers.pending.length - state.2.val)
    (fun state => PlacementMenu state.1) PlacementMenu
    ?_ ?_ (actions,index) valid output success
  · intro state next valid result
    exact capture_body g player candidates state.1 state.2 valid (.cont next) result
  · intro state output valid result
    exact capture_body g player candidates state.1 state.2 valid (.done output) result

 theorem trigger_actions (g : Game) (actions : alloc.vec.Vec Action)
    (success : triggers.Game.trigger_actions g = .ok actions) : PlacementMenu actions := by
  unfold triggers.Game.trigger_actions at success
  obtain ⟨actor,ownership,success⟩ := bind_success _ _ _ success
  have empty : PlacementMenu (alloc.vec.Vec.new Action) := by
    intro action member
    simpa [alloc.vec.Vec.new] using member
  cases actor with
  | none =>
    exact push_placement _ actions .Concede empty True.intro success
  | some player =>
    obtain ⟨candidates,targets,success⟩ := bind_success _ _ _ success
    obtain ⟨placed,scan,success⟩ := bind_success _ _ _ success
    have valid := capture_loop g player candidates _ 0#usize empty placed scan
    exact push_placement placed actions .Concede valid True.intro success

/-- Ordinary legal actions imply that captured-trigger placement is finished.
    This follows from the actual menu, rather than an inventory assumption. -/
 theorem ordinary_actor_none (g : Game) (actions : alloc.vec.Vec Action) (action : Action)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : action ∈ actions.val) (ordinary : ¬ PlacementChoice action) :
    triggers.Batch.actor g.triggers = .ok none := by
  unfold Game.legal_actions at menu
  simp only [live, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte] at menu
  obtain ⟨actor,ownership,menu⟩ := bind_success _ _ _ menu
  cases actor with
  | none => exact ownership
  | some player =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, bind_ok] at menu
    exact False.elim (ordinary (trigger_actions g actions menu action member))

 theorem ordinary_empty (g : Game) (actions : alloc.vec.Vec Action) (action : Action)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : action ∈ actions.val) (ordinary : ¬ PlacementChoice action) :
    g.triggers.pending.val = [] :=
  TriggerPlacement.none_is_empty g.triggers
    (ordinary_actor_none g actions action live menu member ordinary)

#print axioms trigger_actions
#print axioms ordinary_empty
#print axioms selection_loop

#print axioms TriggerPlacement.actor_presence
#print axioms TriggerPlacement.none_is_empty
#print axioms loop_success
#print axioms push_placement

end TriggerMenu
