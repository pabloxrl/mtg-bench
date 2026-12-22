import ActivatedCombatArithmetic

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatTotals

theorem attackers (g : Game) (combat : ActivatedCombatMembership.Valid g) :
    (g.combat.val.map Combat.attacker).Nodup := by
  have mapped : (g.combat.val.map Combat.attacker).map UScalar.val =
      (g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker := by
    simp [List.map_map,Function.comp_def,TwoDeck.combat]
  exact List.Nodup.of_map UScalar.val (mapped ▸ combat.attackers)

theorem blockers (g : Game) (combat : ActivatedCombatMembership.Valid g) :
    (AdvancedBudget.blockerIds g g.combat.length).Nodup := by
  have mapped : (AdvancedBudget.blockerIds g g.combat.length).map UScalar.val =
      (g.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers := by
    simp [AdvancedBudget.blockerIds,alloc.vec.Vec.length,List.map_flatMap,List.flatMap_map,
      Function.comp_def,TwoDeck.combat]
  exact List.Nodup.of_map UScalar.val (mapped ▸ combat.blockers)

theorem cast_power (ps : List Permanent)
    (nonnegative : ∀ p ∈ ps, 0 ≤ (TwoDeck.power p.card.val : Int) + p.temporary.power.val) :
    ((ps.map AdvancedBudget.effectivePower).sum : Int) =
      (ps.map (fun p => (TwoDeck.power p.card.val : Int) + p.temporary.power.val)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := nonnegative p (List.mem_cons_self)
    have tail := ih (fun q hq => nonnegative q (List.mem_cons_of_mem p hq))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,AdvancedBudget.effectivePower] at tail ⊢
    rw [Int.toNat_of_nonneg head,tail]

theorem power (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (player : Player) :
    ((AdvancedSurvivors.board g player).val.map AdvancedBudget.effectivePower).sum ≤ 200 := by
  have bound := ActivatedResource.board_effective_power decks g
    domain.combat.turn.state.core.structural.inventory domain.combat.turn.state.core.resource player
  have cast := cast_power (AdvancedSurvivors.board g player).val (by
    intro p member
    have stats := ActivatedCombatArithmetic.temporary decks g domain player p member
    simp only [SpellTemporaryBounds.Stats] at stats
    omega)
  change (List.map (fun p => (TwoDeck.power p.card.val : Int) + p.temporary.power.val) (AdvancedSurvivors.board g player).val).sum ≤ 138 at bound
  rw [← cast] at bound
  omega

#print axioms attackers
#print axioms blockers
#print axioms cast_power
#print axioms power
end ActivatedCombatTotals
