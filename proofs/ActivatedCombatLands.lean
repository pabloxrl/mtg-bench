import ActivatedCombatPotential

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatLands

theorem global_unique (g : Game) (fresh : InteractionIdentity.Fresh g)
    (a b : Player) (p q : Permanent) (hp : p ∈ (AdvancedSurvivors.board g a).val)
    (hq : q ∈ (AdvancedSurvivors.board g b).val) (same : p.id = q.id) : p = q := by
  have unique : ((g.seats[0].board.val ++ g.seats[1].board.val).map (fun p => p.id.val)).Nodup := by
    simpa only [List.map_append,InteractionIdentity.ids] using fresh.unique
  have one : p ∈ g.seats[0].board.val ++ g.seats[1].board.val := by
    cases a
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ hp
  have two : q ∈ g.seats[0].board.val ++ g.seats[1].board.val := by
    cases b
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ hq
  exact List.inj_on_of_nodup_map unique one two (congrArg UScalar.val same)

theorem outside (g : Game) (fresh : InteractionIdentity.Fresh g)
    (combat : ActivatedCombatMembership.Valid g) (player : Player) (p : Permanent)
    (member : p ∈ (AdvancedSurvivors.board g player).val) (land : TwoDeck.land p.card.val) :
    AdvancedNoncombat.Outside g p.id := by
  intro c hc
  constructor
  · intro same
    obtain ⟨q,hq,id,nonland⟩ := combat.attackerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    have ids : q.id = p.id := (UScalar.eq_of_val_eq id).trans same
    have eq := global_unique g fresh g.active player q p hq member ids
    exact nonland (eq.symm ▸ land)
  · intro present
    obtain ⟨q,hq,id,nonland⟩ := combat.blockerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
      p.id.val (List.mem_map.mpr ⟨p.id,present,rfl⟩)
    have eq := global_unique g fresh (Foundation.other g.active) player q p hq member (UScalar.eq_of_val_eq id)
    exact nonland (eq.symm ▸ land)

#print axioms global_unique
#print axioms outside
end ActivatedCombatLands
