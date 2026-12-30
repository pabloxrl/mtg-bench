import SharedExactClock
import SharedRecipeCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactGrowth
noncomputable section
open AdvancedSurvivors AdvancedLedger AdvancedEvents SharedCombatAccumulate SharedCombatBudget
open AdvancedBudget (spent record_gain_bound)
open AdvancedResolve (seatAt)
open SharedCombatResolve (Effect)

theorem gain_bound (g : Game) (cap : Nat)
    (attackers : (g.combat.val.map Combat.attacker).Nodup)
    (blockers : (blockerIds g g.combat.length).Nodup)
    (powers : ∀ player, ((board g player).val.map effectivePower).sum ≤ cap)
    (he : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ potential g g.active c.attacker)
    (p : Player) :
    (record ⟨List.replicate 240 0,List.replicate 240 false,List.replicate 2 0,0⟩
      (allEvents g g.combat.length)).gain[index p]! ≤ cap := by
  have hi : index p < 2 := by cases p <;> decide
  have hr := record_gain_bound
    ⟨List.replicate 240 0,List.replicate 240 false,List.replicate 2 0,0⟩
    (allEvents g g.combat.length) (index p) (by simpa using hi)
  have hz : (List.replicate 2 0 : List Nat)[index p]! = 0 := by cases p <;> rfl
  simp only [hz,Nat.zero_add] at hr
  by_cases hp : p = g.active
  · subst p
    have hs := all_active g g.combat.length (by rfl) he
    have bound := SpellCombatLookupBudget.sum_bound (board g g.active).val _ effectivePower attackers
    have seatCap := powers g.active
    have full : g.combat.val.take g.combat.length = g.combat.val := List.take_length
    rw [full] at hs
    have capbound : powerSum g g.active (g.combat.val.map Combat.attacker) ≤ cap := bound.trans seatCap
    omega
  · have hpo : p = Foundation.other g.active := by
      have opposite : ∀ a b : Player, a ≠ b → a = Foundation.other b := by
        intro a b different
        cases a <;> cases b
        · exact (different rfl).elim
        · rfl
        · rfl
        · exact (different rfl).elim
      exact opposite p g.active hp
    rw [hpo] at hr ⊢
    have hs := all_defender g g.combat.length (by rfl)
    have bound := SpellCombatLookupBudget.sum_bound (board g (Foundation.other g.active)).val _ effectivePower blockers
    have seatCap := powers (Foundation.other g.active)
    have capbound : powerSum g (Foundation.other g.active) (blockerIds g g.combat.length) ≤ cap := bound.trans seatCap
    omega

theorem growth (g r : Game) (domain : SharedCombatResolve.Domain g) (effect : Effect g r)
    (powers : ∀ player, ((AdvancedSurvivors.board g player).val.map SharedCombatBudget.effectivePower).sum ≤ 194) :
    ∀ player, (seatAt r player).life.val ≤ (seatAt g player).life.val + 194 := by
  obtain ⟨ledger,al,dl,m0,m1,cleared,recorded,activeLife,defenderLife,hm0,hm1,removed,state⟩ := effect
  have gains : ∀ player, (ledger.gain.val[AdvancedEvents.index player]!).val ≤ 194 := by
    intro player
    have bound := gain_bound g 194 domain.attackers domain.blockers powers domain.assignedPower player
    rw [← recorded] at bound
    have inside : AdvancedEvents.index player < ledger.gain.val.length := by
      cases player <;> simp [AdvancedEvents.index]
    simpa [AdvancedLedger.abstract,List.getElem?_eq_getElem inside] using bound
  have ga := gains g.active
  have gd := gains (Foundation.other g.active)
  obtain ⟨batch,s0,s1,pending,h0,h1,frame⟩ := removed
  rw [state]
  split_ifs <;> rw [frame] <;> intro player
  all_goals cases player <;> cases act : g.active
  all_goals
    simp [AdvancedResolve.seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
      h0.1,h1.1,hm0.life,hm1.life,AdvancedResolve.hurtSeats,AdvancedResolve.credited,
      AdvancedResolve.idx,Foundation.other,AdvancedEvents.index,act] at ga gd activeLife defenderLife ⊢
  all_goals omega

/-- The aggregate premise comes from inventory and the initialized exact recipe
budget, including temporary boosts and persistent counters. -/
theorem powers (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g) (exactBudget : SharedExactAllocation.Budget decks g) :
    ∀ player, ((board g player).val.map effectivePower).sum ≤ 194 := by
  intro player
  apply SharedExactPower.seat decks g core.inventory core.resources.1 exactBudget player
  · intro p member
    cases player
    · exact core.board 0 p member
    · exact core.board 1 p member
  · intro p member
    have present : p ∈ SpellResource.objects g := by
      cases player <;> simp only [SpellResource.objects,List.mem_append]
      · exact Or.inl member
      · exact Or.inr member
    exact (core.temporary.nonnegative p present).1
  · exact SharedTemporaryBounds.board_power decks g core.inventory core.temporary player

theorem bounded_growth (decks : Player → cards.Deck) (g r : Game)
    (core : SharedRecipeCore.Core decks g) (exactBudget : SharedExactAllocation.Budget decks g)
    (domain : SharedCombatResolve.Domain g) (effect : Effect g r) :
    ∀ player, (seatAt r player).life.val ≤ (seatAt g player).life.val + 194 :=
  growth g r domain effect (powers decks g core exactBudget)

#print axioms powers
#print axioms bounded_growth
#print axioms gain_bound
#print axioms growth
end
end SharedExactGrowth
