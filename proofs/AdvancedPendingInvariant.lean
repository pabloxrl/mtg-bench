import AdvancedCombatData
import AdvancedBoundaryState
import AdvancedPendingWitness
import AdvancedSurvivorRelations

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedPendingInvariant
open AdvancedCombatData AdvancedResolve

theorem assembled {decks g r i} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block ∨ g.phase = .Damage) (hd : Data decks g r)
    (ho : r.outcome = none) (hn : AdvancedPending.Next r (some i))
    (hc : TwoDeck.LifeClock (TwoDeck.abstract r))
    (he : ∀ c ∈ (TwoDeck.abstract r).combat, CombatState.Entry (TwoDeck.abstract r) c)
    (ha : ((TwoDeck.abstract r).combat.map TwoDeck.Combat.attacker).Nodup)
    (hb : ((TwoDeck.abstract r).combat.flatMap TwoDeck.Combat.blockers).Nodup)
    (hl : ∀ p, 0 < (seatAt r p).life.val) : CombatInvariant.Inv decks r := by
  let seats := (TwoDeck.abstract r).seats
  let cs := (TwoDeck.abstract r).combat
  have hactive : r.active = g.active := by rw [hd.frame]
  have hab : TwoDeck.abstract r = AdvancedBoundaryState.damage (TwoDeck.abstract g) seats cs
      r.first_damage_step (r.early_participants.val.map UScalar.val) := by
    rw [hd.frame]
    simp [AdvancedBoundaryState.damage,seats,cs,TwoDeck.abstract,TwoDeck.phase,ho]
  have hs : ∀ p, TwoDeck.seatValid (decks p) (seats p) := by
    intro p
    cases p
    · exact hd.seats .One
    · exact hd.seats .Two
  have hid : (TwoDeck.boardIds (AdvancedBoundaryState.damage (TwoDeck.abstract g) seats cs
      r.first_damage_step (r.early_participants.val.map UScalar.val))).Sublist
      (TwoDeck.boardIds (TwoDeck.abstract g)) := by
    simpa [TwoDeck.boardIds,AdvancedBoundaryState.damage,seats,TwoDeck.abstract,TwoDeck.seat,
      TwoDeck.permanent,List.map_map,Function.comp_def,seatAt,TwoDeck.player] using (hd.ids .One).append (hd.ids .Two)
  refine ⟨?_,hd.budget,hc⟩
  rw [hab]
  have hphase : (TwoDeck.abstract g).phase = .block ∨ (TwoDeck.abstract g).phase = .damage := by
    rcases hp with hp | hp <;> simp [TwoDeck.abstract,TwoDeck.phase,hp]
  refine AdvancedBoundaryState.valid h.valid hphase seats cs r.first_damage_step
    (r.early_participants.val.map UScalar.val) hs hid ha hb ?_ ?_ ?_
  · rw [← hab]
    exact he
  · have hw := AdvancedPendingWitness.witness hn
    rw [hab] at hw
    exact hw
  · intro p
    cases p
    · exact hl .One
    · exact hl .Two

end AdvancedPendingInvariant
