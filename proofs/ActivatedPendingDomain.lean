import ActivatedResponseDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPendingDomain

theorem potential (g : Game) (fresh : InteractionIdentity.Fresh g) (player : Player)
    (p : Permanent) (member : p ∈ (AdvancedSurvivors.board g player).val)
    (physical : p.token = none) (counters : p.plus_one_counters.val = 0) :
    AdvancedBudget.potential g player p.id = TwoDeck.combatPower (TwoDeck.permanent p) := by
  unfold AdvancedBudget.potential SpellCombatLookupBudget.potential
  cases found : (AdvancedSurvivors.board g player).val.find? (fun q => q.id == p.id) with
  | none =>
    have absent := List.find?_eq_none.mp found p member
    simp at absent
  | some q =>
    have present := List.mem_of_find?_eq_some found
    have same : q.id = p.id := by simpa using List.find?_some found
    have eq := InteractionIdentity.board_unique g fresh player q present p member same
    simp [eq,AdvancedBudget.effectivePower,TwoDeck.combatPower,TwoDeck.permanent,physical,counters]

theorem pending (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g) : CombatPending.Domain g := by
  have resolver := ActivatedResolverDomain.resolve decks g domain live allocations
  have combat := domain.live.combat.combat
  refine ⟨by have := resolver.combat_bound; omega,resolver.boards g.active,resolver.cards g.active,?_,resolver.unique g.active,?_,?_⟩
  · intro p member
    have base := AdvancedAccumulate.power_bound p.card (resolver.cards g.active p member)
    have budget := resolver.powerBudget g.active p member
    exact LegacyCharacteristics.power p (resolver.physical g.active p member)
      (resolver.counters g.active p member) (by omega) ⟨budget.1,by omega⟩
  · intro c member
    obtain ⟨p,hp,id,nonland⟩ := combat.attackerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,member,rfl⟩)
    have same : p.id = c.attacker := UScalar.eq_of_val_eq id
    have source := (allocations c member).2
    rw [← same,potential g domain.live.combat.turn.state.core.structural.identities g.active p hp
      (resolver.physical g.active p hp) (resolver.counters g.active p hp)] at source
    exact ⟨p,hp,same,resolver.cards g.active p hp,source⟩
  · intro c member
    have entry := resolver.entries c member
    exact ⟨by rw [entry.2.1]; exact entry.1,(allocations c member).1⟩

@[step] theorem menu (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none) :
    Game.legal_actions g ⦃ r => CombatAssignMenu.Menu g r.val ⦄ := by
  have resolver := ActivatedResolverDomain.resolve decks g domain live allocations
  have pendingDomain := pending decks g domain live allocations
  apply WP.spec_mono (AdvancedMenus.menu g resolver.toDomain resolver.toughnessBudget
    domain.live.combat.turn.state.geometry.combat
    (fun c hc => ⟨(resolver.entries c hc).1,(resolver.entries c hc).2.1,(allocations c hc).1⟩)
    phase live point domain.live.combat.turn.state.core.structural.triggers_empty)
  intro actions result
  rcases result with ⟨next,shape⟩ | ⟨i,c,next,selected,shape⟩
  · exact Or.inl ⟨(CombatPending.next_equiv pendingDomain none).mpr next,shape⟩
  · exact Or.inr ⟨i,c,(CombatPending.next_equiv pendingDomain (some i)).mpr next,selected,shape⟩

#print axioms potential
#print axioms pending
#print axioms menu
end ActivatedPendingDomain
