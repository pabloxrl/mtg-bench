import SharedCombatMembership

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatLandExclusion

theorem outside (g : Game) (fresh : InteractionIdentity.Fresh g)
    (combat : SharedCombatMembership.Valid g) (player : Player) (p : Permanent)
    (member : p ∈ (AdvancedSurvivors.board g player).val) (land : SharedStable.land p = true) :
    AdvancedNoncombat.Outside g p.id := by
  intro c hc
  constructor
  · intro same
    obtain ⟨q,hq,id,nonland⟩ := combat.attackerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    have ids : q.id = p.id := (UScalar.eq_of_val_eq id).trans same
    have eq := ActivatedCombatLands.global_unique g fresh g.active player q p hq member ids
    rw [eq,land] at nonland
    contradiction
  · intro present
    obtain ⟨q,hq,id,nonland⟩ := combat.blockerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
      p.id.val (List.mem_map.mpr ⟨p.id,present,rfl⟩)
    have eq := ActivatedCombatLands.global_unique g fresh (Foundation.other g.active) player q p hq member (UScalar.eq_of_val_eq id)
    rw [eq,land] at nonland
    contradiction

#print axioms outside
end SharedCombatLandExclusion
