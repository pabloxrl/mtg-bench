import SharedGeometry
import SharedCombatMembership
import ActivatedBlock

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatGeometry

theorem bound (g : Game) (fresh : InteractionIdentity.Fresh g)
    (capacity : g.next_id.val ≤ 240) (membership : SharedCombatMembership.Valid g) :
    SharedGeometry.Bounded g := by
  have reference (player : Player) (id : Nat) (ref : SharedCombatMembership.Reference g player id) : id < 240 := by
    obtain ⟨p,hp,equal,_⟩ := ref
    have below : p.id.val < g.next_id.val := by
      apply fresh.below p.id.val
      unfold InteractionIdentity.ids
      cases player
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    omega
  constructor
  · have size := membership.attackers.length_le_of_subset (show
        ((g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker) ⊆ List.range 240 from by
      intro id member
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
      exact List.mem_range.mpr (reference g.active c.attacker (membership.attackerRefs c hc)))
    simpa [alloc.vec.Vec.length] using size
  · intro c hc
    have member : TwoDeck.combat c ∈ g.combat.val.map TwoDeck.combat := List.mem_map.mpr ⟨c,hc,rfl⟩
    have sub := ActivatedBlock.entry_sublist _ (TwoDeck.combat c) member
    have distinct := sub.nodup membership.blockers
    have size := distinct.length_le_of_subset (show (TwoDeck.combat c).blockers ⊆ List.range 240 from by
      intro id hid
      exact List.mem_range.mpr (reference (Foundation.other g.active) id (membership.blockerRefs _ member id hid)))
    simpa [TwoDeck.combat,alloc.vec.Vec.length] using size

#print axioms bound
end SharedCombatGeometry
