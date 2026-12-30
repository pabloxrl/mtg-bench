import SharedCombatBudget

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatCost
noncomputable section
open AdvancedEvents AdvancedSurvivors SharedCombatAccumulate
open SharedCombatBudget
open AdvancedBudget (controller spent index_other)

def Controlled (g : Game) (es : List Event) : Prop :=
  ∀ e ∈ es, controller e = index g.active ∨ controller e = index (Foundation.other g.active)

theorem append {g : Game} {left right : List Event}
    (a : Controlled g left) (b : Controlled g right) : Controlled g (left ++ right) := by
  intro e member
  exact (List.mem_append.mp member).elim (a e) (b e)

theorem blockers (g : Game) (c : Combat) (a : Permanent) (j : Nat) :
    Controlled g (SharedCombatEvents.blockerEvents g c a j) := by
  unfold SharedCombatEvents.blockerEvents
  split
  · simp [Controlled]
  · split_ifs <;> simp [Controlled,controller]

theorem events (g : Game) (c : Combat) (a : Permanent) (n : Nat) :
    Controlled g (SharedCombatBlockers.events g c a n) := by
  intro e member
  obtain ⟨j,hj,member⟩ := List.mem_flatMap.mp member
  exact blockers g c a j e member

theorem combat (g : Game) (c : Combat) : Controlled g (combatEvents g c) := by
  unfold combatEvents
  split
  · simp [Controlled]
  · rename_i a found
    apply append
    · split_ifs <;> simp [Controlled,controller]
    · exact events g c a c.blockers.length

theorem all (g : Game) (n : Nat) : Controlled g (allEvents g n) := by
  intro e member
  obtain ⟨c,hc,member⟩ := List.mem_flatMap.mp member
  exact combat g c e member

theorem partition (g : Game) (es : List Event) (controlled : Controlled g es) :
    cost es = spent (index g.active) es + spent (index (Foundation.other g.active)) es := by
  have different := index_other g.active
  induction es with
  | nil => simp [cost,spent]
  | cons e es ih =>
    have tail := ih (fun x hx => controlled x (List.mem_cons_of_mem _ hx))
    have head := controlled e (by simp)
    have amountSplit : amount e = (if controller e = index g.active then amount e else 0) +
        (if controller e = index (Foundation.other g.active) then amount e else 0) := by
      rcases head with head | head <;> simp [head,different,Ne.symm different]
    simp only [cost,spent,List.map_cons,List.sum_cons] at tail ⊢
    omega

/-- Aggregate cost uses distinct object identities, not the product of board
capacity and maximum power. The same proof covers every loop prefix. -/
theorem bounded (g : Game)
    (attackers : (g.combat.val.map Combat.attacker).Nodup)
    (blockers : (SharedCombatBudget.blockerIds g g.combat.length).Nodup)
    (powers : ∀ player, ((board g player).val.map effectivePower).sum ≤ 214)
    (assigned : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ potential g g.active c.attacker)
    (n : Nat) (inside : n ≤ g.combat.length) : cost (allEvents g n) ≤ 428 := by
  have active := all_active g n inside assigned
  have defender := all_defender g n inside
  have attackUnique : ((g.combat.val.take n).map Combat.attacker).Nodup :=
    attackers.sublist ((List.take_sublist n g.combat.val).map Combat.attacker)
  have blockSub : (SharedCombatBudget.blockerIds g n).Sublist
      (SharedCombatBudget.blockerIds g g.combat.length) := by
    unfold SharedCombatBudget.blockerIds
    rw [show g.combat.val.take g.combat.length = g.combat.val from List.take_length]
    exact (List.take_sublist n g.combat.val).flatMap (fun c => c.blockers.val)
  have blockUnique := blockers.sublist blockSub
  have a := (SpellCombatLookupBudget.sum_bound (board g g.active).val _ effectivePower attackUnique).trans (powers g.active)
  have b := (SpellCombatLookupBudget.sum_bound (board g (Foundation.other g.active)).val _ effectivePower blockUnique).trans
    (powers (Foundation.other g.active))
  rw [partition g _ (all g n)]
  change powerSum g g.active ((g.combat.val.take n).map Combat.attacker) ≤ 214 at a
  change powerSum g (Foundation.other g.active) (SharedCombatBudget.blockerIds g n) ≤ 214 at b
  omega

#print axioms bounded
end
end SharedCombatCost
