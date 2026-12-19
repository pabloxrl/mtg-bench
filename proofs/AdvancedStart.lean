import AdvancedPendingInvariant

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedStart
open AdvancedResolve AdvancedClock AdvancedCombatData

theorem alive {decks g} (h : CombatInvariant.Inv decks g) (ho : g.outcome = none) :
    ∀ p, 0 < (seatAt g p).life.val := by
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩
  rw [show (TwoDeck.abstract g).outcome = none by simp [TwoDeck.abstract,ho]] at hl
  intro p
  exact hl (TwoDeck.player p)

theorem groups {decks g r} (h : CombatInvariant.Inv decks g)
    (hr : r = {AdvancedGameDomain.prepare g with early_participants := r.early_participants, first_damage_step := !r.early_participants.val.isEmpty}) :
    (∀ c ∈ (TwoDeck.abstract r).combat, CombatState.Entry (TwoDeck.abstract r) c) ∧
    ((TwoDeck.abstract r).combat.map TwoDeck.Combat.attacker).Nodup ∧
    ((TwoDeck.abstract r).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
  rw [hr]
  refine ⟨?_,?_,?_⟩
  · intro c hc
    have he := CombatState.entries h.valid c hc
    exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,by simp [TwoDeck.abstract,TwoDeck.phase],
      by simp [TwoDeck.abstract,TwoDeck.phase]⟩
  · rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha,_⟩
    exact ha
  · rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩
    exact hb

theorem pending_valid {decks g r i} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none) (point : g.priority_point = none)
    (hr : r = {AdvancedGameDomain.prepare g with early_participants := r.early_participants, first_damage_step := !r.early_participants.val.isEmpty})
    (hn : AdvancedPending.Next r (some i)) : CombatInvariant.Inv decks r := by
  have hd := AdvancedGameDomain.started_domain h hp point hr
  have hc : TwoDeck.LifeClock (TwoDeck.abstract r) := (abstract_clock r).mpr ⟨InteractionCombatClock.from_legacy r hd.life_clock,hd.snapshot⟩
  have hs := groups h hr
  apply AdvancedPendingInvariant.assembled h (Or.inl hp) point (initialized h (empty_stack h (Or.inl hp) point) hr)
    (by rw [hr]; exact ho) hn hc hs.1 hs.2.1 hs.2.2
  rw [hr]
  exact alive (g := g) h ho

end AdvancedStart
