import AdvancedStart
import AdvancedPrunedEntries
import AdvancedSurvivorRelations
import AdvancedAllocationDomain

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedEarly
open AdvancedResolve AdvancedClock AdvancedCombatData AdvancedStepDomain AdvancedAdvance AdvancedSurvivors

structure Second (decks : TwoDeck.Player → cards.Deck) (g r : Game) : Prop where
  data : Data decks g r
  domain : AdvancedResolve.Domain r
  clock : TwoDeck.LifeClock (TwoDeck.abstract r)
  outside : ∀ player, ∀ p ∈ (board r player).val, Land p → AdvancedNoncombat.Outside r p.id
  outcome : r.outcome = none
  alive : ∀ p, 0 < (seatAt r p).life.val
  entries : ∀ c ∈ (TwoDeck.abstract r).combat, CombatState.Entry (TwoDeck.abstract r) c
  attackers : ((TwoDeck.abstract r).combat.map TwoDeck.Combat.attacker).Nodup
  blockers : ((TwoDeck.abstract r).combat.flatMap TwoDeck.Combat.blockers).Nodup

/-- The state after early damage and pruning has all reusable game properties,
    whether it pauses for normal assignments or immediately resolves normally. -/
theorem after_early_general {decks g initial first second}
    (h : CombatInvariant.Inv decks g) (hd : AdvancedAdvance.Domain initial)
    (hdata : Data decks g initial) (hbasis : AdvancedAllocationDomain.Basis g initial)
    (halive : ∀ p, 0 < (seatAt initial p).life.val)
    (hf : initial.first_damage_step = true) (he : Effect initial first)
    (hout : first.outcome = none) (hr : Pruned first second) : Second decks g second := by
  obtain ⟨hsecond,hlife⟩ := second_domain hd.toResolve hd.life_clock hd.turn_min hd.turn_max hd.phase hf
    (hd.snapshot hf) hd.capacity hd.effective_toughness hd.lands_outside he hr.1 hr.2
  have ht : second.turn = initial.turn := by
    rw [hr.1]
    exact (effect_frames he).1
  have hbound := life_domain second hlife (by rw [ht]; exact hd.turn_min) (by rw [ht]; exact hd.turn_max)
  have hfirstBound : ∀ p, (seatAt first p).life.val ≤ 40000 := by
    intro p
    have hb := hbound p
    rw [hr.1] at hb
    exact hb
  have hfirstData := AdvancedCombatData.effect hdata hd.toResolve he hfirstBound hd.effective_toughness hd.lands_outside
  have hsecondData := AdvancedCombatData.pruned hfirstData hr
  have hentries : second.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries second g.combat.val := by
    calc
      second.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries (nextStep first) first.combat.val := hr.2
      _ = AdvancedSurvivors.entries second initial.combat.val := by rw [hr.1,effect_combat he]; rfl
      _ = AdvancedSurvivors.entries second g.combat.val := hbasis second
  have ha : second.active = g.active := by rw [hsecondData.frame]
  have hphase : second.phase = .Damage := by rw [hsecondData.frame]
  have hgroups := AdvancedPrunedEntries.retained h hsecondData.origins ha hphase hentries
  refine ⟨hsecondData,hsecond,?_,?_,?_,?_,hgroups.1,hgroups.2.1,hgroups.2.2⟩
  · apply (abstract_clock second).mpr
    exact ⟨InteractionCombatClock.from_legacy second hlife,by rw [hr.1]; simp [nextStep]⟩
  · intro player p hpm hland
    obtain ⟨old,hold,hiid,hcard,_,_⟩ := hsecondData.origins player p hpm
    have hlold : TwoDeck.land old.card.val := by simpa [TwoDeck.land,Land,hcard] using hland
    have hex := AdvancedGameDomain.lands_outside h player old hold hlold
    rw [hiid] at hex
    exact AdvancedSurvivorRelations.outside_list second second g.combat.val p.id hentries hex
  · rw [hr.1]
    exact hout
  · have hfAlive := AdvancedEffectFacts.alive he halive hout
    rw [hr.1]
    exact hfAlive

theorem after_early {decks g initial first second}
    (h : CombatInvariant.Inv decks g) (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none)
    (hi : initial = {AdvancedGameDomain.prepare g with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty})
    (hf : initial.first_damage_step = true) (he : Effect initial first)
    (hout : first.outcome = none) (hr : Pruned first second) : Second decks g second := by
  have hd := AdvancedGameDomain.started_domain h hp point hi
  have hdata := initialized h (AdvancedCombatData.empty_stack h (Or.inl hp) point) hi
  have hbasis : AdvancedAllocationDomain.Basis g initial := by intro post; rw [hi]
  have halive : ∀ p, 0 < (seatAt initial p).life.val := by rw [hi]; exact AdvancedStart.alive (g := g) h ho
  exact after_early_general h hd hdata hbasis halive hf he hout hr

theorem pending_valid {decks g initial first second i}
    (h : CombatInvariant.Inv decks g) (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none)
    (hi : initial = {AdvancedGameDomain.prepare g with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty})
    (hf : initial.first_damage_step = true) (he : Effect initial first)
    (hout : first.outcome = none) (hr : Pruned first second)
    (hn : AdvancedPending.Next second (some i)) : CombatInvariant.Inv decks second := by
  have hs := after_early h hp point ho hi hf he hout hr
  exact AdvancedPendingInvariant.assembled h (Or.inl hp) point hs.data hs.outcome hn hs.clock
    hs.entries hs.attackers hs.blockers hs.alive

end AdvancedEarly
