import CombatMenus
import InteractionPriority

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceClone

theorem spec_eq {α : Type} {m : Result α} {x : α}
    (h : m ⦃ r => r = x ⦄) : m = .ok x := by
  cases m using Result.cases <;> simp_all


theorem returns {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
  cases m using Result.cases <;> simp_all

@[simp] theorem clone_vec {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α)
    (h : ∀ x, inst.clone x = .ok x) :
    alloc.vec.CloneVec.clone inst v = .ok v := by
  have hv := CombatMenus.clone_vec inst v (fun x _ => h x)
  exact spec_eq hv

@[simp] theorem combat (c : Combat) :
    Combat.Insts.CoreCloneClone.clone c = .ok c := by
  have h := CombatMenus.clone_combat c
  exact spec_eq h

@[simp] theorem cards_vec (v : alloc.vec.Vec cards.Card) :
    alloc.vec.CloneVec.clone cards.Card.Insts.CoreCloneClone v = .ok v :=
  clone_vec _ v (fun _ => rfl)

@[simp] theorem permanents_vec (v : alloc.vec.Vec Permanent) :
    alloc.vec.CloneVec.clone Permanent.Insts.CoreCloneClone v = .ok v :=
  clone_vec _ v Mana.clone_permanent

@[simp] theorem combat_vec (v : alloc.vec.Vec Combat) :
    alloc.vec.CloneVec.clone Combat.Insts.CoreCloneClone v = .ok v :=
  clone_vec _ v combat

@[simp] theorem seat (s : Seat) : Seat.Insts.CoreCloneClone.clone s = .ok s := by
  simp only [Seat.Insts.CoreCloneClone.clone, cards_vec, permanents_vec,
    core.clone.impls.CloneU16.clone, lift, bind_ok]


@[simp] theorem clone_array {α : Type} {n : Usize} (inst : core.clone.Clone α) (v : Array α n)
    (h : ∀ x, inst.clone x = .ok x) :
    core.array.CloneArray.clone inst v = .ok v := by
  have hv := core.array.CloneArray.clone_spec inst v (fun x _ => h x)
  exact spec_eq (WP.spec_mono hv (fun _ h => h.symm))

@[simp] theorem declaration (d : Option MulliganDeclaration) :
    (core.option.Option.Insts.CoreCloneClone MulliganDeclaration.Insts.CoreCloneClone).clone d = .ok d := by
  cases d <;> simp [core.option.Option.Insts.CoreCloneClone,
    core.option.Option.Insts.CoreCloneClone.clone, MulliganDeclaration.Insts.CoreCloneClone,
    MulliganDeclaration.Insts.CoreCloneClone.clone]

/-- Genuine extraction of the derived Rust Clone, including every owned vector
    and RNG. No validity premise or successful-clone premise is required. -/
@[simp] theorem outcome (o : Option Outcome) :
    core.option.Option.Insts.CoreCloneClone.clone Outcome.Insts.CoreCloneClone o = .ok o := by
  cases o <;> simp [core.option.Option.Insts.CoreCloneClone.clone,
    Outcome.Insts.CoreCloneClone,Outcome.Insts.CoreCloneClone.clone]

@[simp] theorem priority_point (p : Option PriorityPoint) :
    core.option.Option.Insts.CoreCloneClone.clone PriorityPoint.Insts.CoreCloneClone p = .ok p := by
  cases p <;> simp [core.option.Option.Insts.CoreCloneClone.clone,
    PriorityPoint.Insts.CoreCloneClone.clone]

@[simp] theorem trigger_batch (batch : triggers.Batch) :
    triggers.Batch.Insts.CoreCloneClone.clone batch = .ok batch := by
  unfold triggers.Batch.Insts.CoreCloneClone.clone
  rw [clone_vec _ batch.pending (fun _ => rfl)]
  simp [Player.Insts.CoreCloneClone.clone]

theorem game (g : Game) : Game.Insts.CoreCloneClone.clone g = .ok g := by
  unfold Game.Insts.CoreCloneClone.clone
  rw [clone_array _ g.seats (fun _ => seat _)]
  rw [clone_array _ g.mana (fun _ => rfl)]
  rw [clone_vec _ g.stack InteractionPriority.clone_spell]
  rw [clone_array _ g.kept (fun _ => rfl)]
  rw [clone_array _ g.declarations declaration]
  rw [clone_array _ g.mulligans (fun _ => rfl)]
  rw [clone_array _ g.bottom (fun _ => rfl)]
  simp [combat_vec, Player.Insts.CoreCloneClone.clone,Phase.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU16.clone,core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneU8.clone,core.clone.impls.CloneBool.clone,lift,
    interaction.PriorityWindow.Insts.CoreCloneClone.clone]

end InterfaceClone
