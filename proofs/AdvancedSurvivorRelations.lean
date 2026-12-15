import AdvancedNoncombat
import AdvancedSurvivors

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedSurvivorRelations
open AdvancedSurvivors AdvancedNoncombat

/-- Pruning preserves exclusion: it cannot introduce an attacker or blocker
    that was absent from the preceding damage step. -/
theorem outside (g r : Game) (id : U8)
    (he : r.combat.val.map TwoDeck.combat = entries g g.combat.val)
    (ho : Outside g id) : Outside r id := by
  intro c hc
  have hm : TwoDeck.combat c ∈ entries g g.combat.val := by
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

end AdvancedSurvivorRelations
