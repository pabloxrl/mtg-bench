import AdvancedPreservation

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedSurvivorBudget
open AdvancedSurvivors AdvancedBudget

theorem entries_blockers (g : Game) (cs : List Combat) :
    ((entries g cs).map (fun c => c.blockers.length)).sum ≤
      (cs.map (fun c => c.blockers.length)).sum := by
  induction cs with
  | nil => simp [entries]
  | cons c cs ih =>
    have hb := List.length_filter_le (live g (Foundation.other g.active)) c.blockers.val
    cases hl : live g g.active c.attacker <;>
      simp only [entries, List.filter_cons, hl, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, List.map_map, Function.comp_def, entry, List.length_map, Blockers] at * <;>
      change _ ≤ c.blockers.val.length + _ <;>
      omega

theorem retained_blockers (g r : Game)
    (he : r.combat.val.map TwoDeck.combat = entries g g.combat.val) :
    blockersCount r r.combat.length ≤ blockersCount g g.combat.length := by
  have hs := congrArg (fun cs : List TwoDeck.Combat => (cs.map (fun c => c.blockers.length)).sum) he
  simp only [List.map_map, Function.comp_def, TwoDeck.combat, List.length_map] at hs
  simp only [blockersCount, List.take_length]
  rw [hs]
  exact entries_blockers g g.combat.val

end AdvancedSurvivorBudget
