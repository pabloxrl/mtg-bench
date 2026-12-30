import SpellResourcePost
import AdvancedResourcePreservation

open Aeneas Aeneas.Std mtg_engine
namespace SpellResourceCombat
open SpellResource AdvancedResolve AdvancedPreservation
set_option maxHeartbeats 1500000

def stats (p : Permanent) : Int × Int := (p.temporary.power.val,p.temporary.toughness.val)
def abstractStats (p : TwoDeck.Permanent) : Int × Int := (p.temporaryPower,p.temporaryToughness)

theorem marked_stats {s r : Seat} {damage : Array U16 240#usize}
    (h : Marked s r damage) : r.board.val.map stats = s.board.val.map stats := by
  have mapped := congrArg (List.map abstractStats) h.board
  change r.board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) =
    s.board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val))
  simpa [List.map_map,Function.comp_def,abstractStats,TwoDeck.permanent,CombatMark.marked] using mapped

theorem killed_stats {s r : Seat} {dt : Array Bool 240#usize}
    (h : Killed s r dt) : (r.board.val.map stats).Sublist (s.board.val.map stats) := by
  rw [h.board]
  exact List.filter_sublist.map stats

theorem combat_stats {g r : Game} (effect : Effect g r) :
    ((objects r).map stats).Sublist ((objects g).map stats) := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,ho0,ho1,hr⟩ := effect
  have h0 := killed_stats ho0
  have h1 := killed_stats ho1
  rw [marked_stats hm0] at h0
  rw [marked_stats hm1] at h1
  have hb0 := (hurt_properties g al dl .One).1
  have hb1 := (hurt_properties g al dl .Two).1
  simp only [TwoDeck.player] at hb0 hb1
  rw [hb0] at h0
  rw [hb1] at h1
  have boards : objects r = o0.board.val ++ o1.board.val := by
    simp [objects,hr,Array.set_val_eq]
  rw [boards,List.map_append]
  simpa [objects,seatAt,TwoDeck.atPlayer,TwoDeck.player,List.map_append] using h0.append h1

theorem combat_credit {g r : Game} (effect : Effect g r) : graveCredit g ≤ graveCredit r := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,ho0,ho1,hr⟩ := effect
  have h0 := ho0.graveyard
  have h1 := ho1.graveyard
  rw [hm0.graveyard] at h0
  rw [hm1.graveyard] at h1
  have hg0 := (hurt_properties g al dl .One).2
  have hg1 := (hurt_properties g al dl .Two).2
  simp only [TwoDeck.player] at hg0 hg1
  rw [hg0] at h0
  rw [hg1] at h1
  simp [graveCredit,hr,Array.set_val_eq,credits,h0,h1,seatAt,TwoDeck.atPlayer,TwoDeck.player]
  omega

/-- Actual simultaneous combat marking and state-based removal preserve the
    aggregate temporary-effect budget, including both players' graveyard credit. -/
theorem preserves {g r : Game} (budget : Budget g) (effect : Effect g r) : Budget r := by
  have sub := combat_stats effect
  have credit := combat_credit effect
  have positive : ∀ s ∈ (objects g).map stats, 0 ≤ s.1 ∧ 0 ≤ s.2 := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact budget.nonnegative p hp
  have power := SpellResource.sum_sublist _ _ Prod.fst sub (fun s hs => (positive s hs).1)
  have tough := SpellResource.sum_sublist _ _ Prod.snd sub (fun s hs => (positive s hs).2)
  simp only [List.map_map,Function.comp_def,stats] at power tough
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact positive (stats p) (sub.subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  · have old := budget.power
    unfold SpellResource.power at old ⊢
    omega
  · have old := budget.toughness
    unfold SpellResource.toughness at old ⊢
    omega

#print axioms preserves
end SpellResourceCombat
