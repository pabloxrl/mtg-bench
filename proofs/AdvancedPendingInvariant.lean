import AdvancedCombatData
import AdvancedBoundaryState
import AdvancedPendingWitness
import AdvancedSurvivorRelations

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedPendingInvariant
open AdvancedCombatData AdvancedResolve

theorem assembled {decks g r i} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block ∨ g.phase = .Damage) (point : g.priority_point = none) (hd : Data decks g r)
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
  refine ⟨?_,hd.budget,hc,hd.resources,(by rw [hd.frame]; exact h.triggers_empty),hd.plain,h.legacy⟩
  rw [hab]
  have hphase : (TwoDeck.abstract g).phase = .block ∨ (TwoDeck.abstract g).phase = .damage := by
    rcases hp with hp | hp <;> simp [TwoDeck.abstract,TwoDeck.phase,hp]
  refine AdvancedBoundaryState.valid h.valid hphase (by simp [TwoDeck.abstract, point]) seats cs r.first_damage_step
    (r.early_participants.val.map UScalar.val) hs hid ha hb ?_ ?_ ?_
  · rw [← hab]
    exact he
  · have hw := AdvancedPendingWitness.witness hn (by
      intro p hp
      have registered := ((hd.seats r.active).2.2.2.2.2.2 (TwoDeck.permanent p)
        (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
      change p.card.val < 52 at registered
      omega)
    rw [hab] at hw
    exact hw
  · intro p
    cases p
    · exact hl .One
    · exact hl .Two

theorem priority_assembled {decks g r} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block ∨ g.phase = .Damage) (point : g.priority_point = none) (hd : Data decks g r)
    (ho : r.outcome = none) (window : PriorityPoint)
    (he : ∀ c ∈ (TwoDeck.abstract r).combat, CombatState.Entry (TwoDeck.abstract r) c)
    (ha : ((TwoDeck.abstract r).combat.map TwoDeck.Combat.attacker).Nodup)
    (hb : ((TwoDeck.abstract r).combat.flatMap TwoDeck.Combat.blockers).Nodup)
    (hl : ∀ p, 0 < (seatAt r p).life.val) : TwoDeck.Valid decks (TwoDeck.abstract (InteractionCombatAdvance.opened r window)) := by
  let seats := (TwoDeck.abstract r).seats
  let cs := (TwoDeck.abstract r).combat
  have hactive : r.active = g.active := by rw [hd.frame]
  have hab : TwoDeck.abstract (InteractionCombatAdvance.opened r window) = AdvancedBoundaryState.priority (TwoDeck.abstract g) seats cs
      r.first_damage_step (r.early_participants.val.map UScalar.val) (TwoDeck.priorityPoint window) := by
    rw [hd.frame]
    simp [AdvancedBoundaryState.priority,AdvancedBoundaryState.damage,InteractionCombatAdvance.opened,seats,cs,TwoDeck.abstract,TwoDeck.phase,ho]
  have hs : ∀ p, TwoDeck.seatValid (decks p) (seats p) := by
    intro p
    cases p
    · exact hd.seats .One
    · exact hd.seats .Two
  have hid : (TwoDeck.boardIds (AdvancedBoundaryState.priority (TwoDeck.abstract g) seats cs
      r.first_damage_step (r.early_participants.val.map UScalar.val) (TwoDeck.priorityPoint window))).Sublist
      (TwoDeck.boardIds (TwoDeck.abstract g)) := by
    simpa [TwoDeck.boardIds,AdvancedBoundaryState.priority,AdvancedBoundaryState.damage,seats,TwoDeck.abstract,TwoDeck.seat,
      TwoDeck.permanent,List.map_map,Function.comp_def,seatAt,TwoDeck.player] using (hd.ids .One).append (hd.ids .Two)
  rw [hab]
  have hphase : (TwoDeck.abstract g).phase = .block ∨ (TwoDeck.abstract g).phase = .damage := by
    rcases hp with hp | hp <;> simp [TwoDeck.abstract,TwoDeck.phase,hp]
  refine AdvancedBoundaryState.priority_valid h.valid hphase (by simp [TwoDeck.abstract, point]) seats cs r.first_damage_step
    (r.early_participants.val.map UScalar.val) (TwoDeck.priorityPoint window) hs hid ha hb ?_ ?_
  · rw [← hab]
    exact he
  · intro p
    cases p
    · exact hl .One
    · exact hl .Two

end AdvancedPendingInvariant
