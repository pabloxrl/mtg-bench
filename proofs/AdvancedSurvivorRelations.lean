import AdvancedNoncombat
import AdvancedSurvivors

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedSurvivorRelations
open AdvancedSurvivors AdvancedNoncombat

/-- Pruning preserves exclusion: it cannot introduce an attacker or blocker
    that was absent from the preceding damage step. -/
theorem outside_list (g r : Game) (cs : List Combat) (id : U8)
    (he : r.combat.val.map TwoDeck.combat = entries g cs)
    (ho : ∀ c ∈ cs, c.attacker ≠ id ∧ id ∉ c.blockers.val) : Outside r id := by
  intro c hc
  have hm : TwoDeck.combat c ∈ entries g cs := by
    rw [← he]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  simp only [entries,List.mem_map,List.mem_filter] at hm
  obtain ⟨old,⟨hold,_⟩,heq⟩ := hm
  have hi := congrArg TwoDeck.Combat.attacker heq
  have hb := congrArg TwoDeck.Combat.blockers heq
  simp only [entry,TwoDeck.combat] at hi hb
  constructor
  · intro hn
    have heid : old.attacker = id := by rw [hn] at hi; scalar_tac
    exact (ho old hold).1 heid
  · intro hn
    have hmem : id.val ∈ (Blockers g old.blockers.val).map UScalar.val := by
      rw [hb]
      exact List.mem_map.mpr ⟨id,hn,rfl⟩
    obtain ⟨x,hx,hid⟩ := List.mem_map.mp hmem
    have heid : x = id := by scalar_tac
    have hxold := (List.mem_filter.mp hx).1
    exact (ho old hold).2 (heid ▸ hxold)

theorem outside (g r : Game) (id : U8)
    (he : r.combat.val.map TwoDeck.combat = entries g g.combat.val)
    (ho : Outside g id) : Outside r id := outside_list g r g.combat.val id he ho

theorem attacker_ids (g : Game) (cs : List Combat) :
    ((entries g cs).map TwoDeck.Combat.attacker).Sublist (cs.map (fun c => c.attacker.val)) := by
  simpa [entries,entry,TwoDeck.combat,List.map_map,Function.comp_def] using
    (List.Sublist.map (fun c : Combat => c.attacker.val)
      (List.filter_sublist (p := fun c => live g g.active c.attacker) (l := cs)))

theorem blocker_ids (g : Game) (cs : List Combat) :
    ((entries g cs).flatMap TwoDeck.Combat.blockers).Sublist
      (cs.flatMap (fun c => c.blockers.val.map UScalar.val)) := by
  induction cs with
  | nil => simp [entries]
  | cons c cs ih =>
    cases hl : live g g.active c.attacker
    · have hnil : ([] : List Nat).Sublist (c.blockers.val.map UScalar.val) := List.nil_sublist _
      simpa [entries,hl] using hnil.append ih
    · have hb := List.Sublist.map UScalar.val
        (List.filter_sublist (p := live g (Foundation.other g.active)) (l := c.blockers.val))
      simpa [entries,entry,TwoDeck.combat,Blockers,hl] using hb.append ih

end AdvancedSurvivorRelations
