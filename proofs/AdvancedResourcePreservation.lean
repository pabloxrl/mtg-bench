import AdvancedPreservation

open Aeneas Aeneas.Std mtg_engine
set_option maxHeartbeats 2000000
namespace AdvancedResourcePreservation
open AdvancedResolve AdvancedPreservation AdvancedBudget AdvancedSurvivors

def abstractPower (p : TwoDeck.Permanent) : Nat :=
  ((TwoDeck.power p.card : Int) + p.temporaryPower).toNat

theorem marked_power_sum {s r : Seat} {damage : Array U16 240#usize}
    (h : Marked s r damage) :
    (r.board.val.map effectivePower).sum = (s.board.val.map effectivePower).sum := by
  have mapped := congrArg (fun ps => (ps.map abstractPower).sum) h.board
  change (r.board.val.map (fun p => ((TwoDeck.power p.card.val : Int) + p.temporary.power.val).toNat)).sum =
    (s.board.val.map (fun p => ((TwoDeck.power p.card.val : Int) + p.temporary.power.val).toNat)).sum
  simpa [List.map_map,Function.comp_def,abstractPower,
    TwoDeck.permanent,CombatMark.marked] using mapped

theorem killed_power_sum {s r : Seat} {dt : Array Bool 240#usize}
    (h : Killed s r dt) :
    (r.board.val.map effectivePower).sum ≤ (s.board.val.map effectivePower).sum := by
  rw [h.board]
  apply List.Sublist.sum_le_sum
  · exact (List.filter_sublist).map effectivePower
  · intros; omega

theorem effect_power_sum {g r : Game} (effect : Effect g r) (player : Player) :
    ((board r player).val.map effectivePower).sum ≤
      ((board g player).val.map effectivePower).sum := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,ho0,ho1,hr⟩ := effect
  have h0 := killed_power_sum ho0
  have h1 := killed_power_sum ho1
  rw [marked_power_sum hm0] at h0
  rw [marked_power_sum hm1] at h1
  have hb0 := (hurt_properties g al dl .One).1
  have hb1 := (hurt_properties g al dl .Two).1
  simp only [TwoDeck.player] at hb0 hb1
  rw [hb0] at h0
  rw [hb1] at h1
  have hrboard : ∀ p, board r p = (match p with | .One => o0 | .Two => o1).board := by
    intro p
    cases p <;> simp [hr,board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.getElem_set]
  rw [hrboard]
  cases player
  · exact h0
  · exact h1

#print axioms effect_power_sum
end AdvancedResourcePreservation
