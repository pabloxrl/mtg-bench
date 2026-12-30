import ActivatedPendingDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAssignmentDomain

theorem snapshot (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g) : CombatSnapshot.Domain g := by
  have resolver := ActivatedResolverDomain.resolve decks g domain live allocations
  have combat := domain.live.combat.combat
  refine ⟨ActivatedPendingDomain.pending decks g domain live allocations,
    resolver.boards,resolver.graves,resolver.cards,resolver.physical,resolver.counters,
    ActivatedResource.bounded decks g domain.live.combat.turn.state.core.structural.inventory domain.live.combat.turn.state.core.resource,
    resolver.ids,resolver.marked_bound,resolver.unique,?_⟩
  intro c member
  have entry := resolver.entries c member
  obtain ⟨p,hp,id,_⟩ := combat.attackerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,member,rfl⟩)
  have attacker : c.attacker.val < 80 := by
    have bound := resolver.ids g.active p hp
    change p.id.val = c.attacker.val at id
    omega
  refine ⟨entry.2.1,entry.1,attacker,?_⟩
  intro bid present
  obtain ⟨q,hq,same,_⟩ := combat.blockerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,member,rfl⟩)
    bid.val (List.mem_map.mpr ⟨bid,present,rfl⟩)
  exact ⟨q,hq,UScalar.eq_of_val_eq same⟩

theorem unique (g : Game) (combat : ActivatedCombatMembership.Valid g)
    (c d : Combat) (hc : c ∈ g.combat.val) (hd : d ∈ g.combat.val)
    (same : c.attacker = d.attacker) : c = d :=
  List.inj_on_of_nodup_map (ActivatedCombatTotals.attackers g combat) hc hd same

#print axioms snapshot
#print axioms unique
end ActivatedAssignmentDomain
