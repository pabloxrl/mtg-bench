import ActivatedDamageBridge

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageEffects

structure Stable (g : Game) : Prop where
  fresh : InteractionIdentity.Fresh g
  resource : SpellResource.Budget g
  temporary : SpellTemporaryBounds.Bounded 320 g
  lands : ActivatedDamageBound.LandsZero g
  plain : LegacyPlain.Plain g

structure Frame (g r : Game) : Prop where
  inventory : ∀ p, (ActivatedInventory.inventory r p).Perm (ActivatedInventory.inventory g p)
  objects : SpellObjects.Retained g r
  remaining : SpellAllocation.Retained g r
  credits : ActivatedPotentialResolution.Credits g r

theorem targets (g : Game) (budget : Nat) (ready : InteractionEffects.Ready g budget) : SpellTargets.Ready g :=
  ⟨fun i => (ready i).bound,fun i => (ready i).cards,fun i => (ready i).unique⟩

theorem target (g r : Game) (target : Target) (amount : U16)
    (ready : SpellTargets.Ready g) (stable : Stable g)
    (effect : InteractionCreatureTargets.Effect g target amount r) : Stable r ∧ Frame g r := by
  have typed := ActivatedDamageBridge.effect g r target amount ready effect
  have objects := SpellObjects.damage g r target amount typed
  have frame := (SpellConservation.damage g r target amount typed).1
  have nextId : r.next_id = g.next_id := by rw [(InteractionEffects.effect_frame g r target amount effect).1]
  have keys : (SpellObjects.keys r).Sublist (SpellObjects.keys g) := (objects 0).append (objects 1)
  have afterPlain : LegacyPlain.Plain r :=
    ⟨SpellPhysical.target_preserved g r target amount stable.plain.1 effect,
      by
        have sub := SpellCounterBound.damage g r target amount typed
        intro i p hp
        obtain ⟨old,member,same⟩ := List.mem_map.mp ((sub i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
        have oldBound := stable.plain.2 i old member
        change old.plus_one_counters.val = p.plus_one_counters.val at same
        omega⟩
  have inventory : ∀ p, (ActivatedInventory.inventory r p).Perm (ActivatedInventory.inventory g p) := by
    apply ActivatedConservation.seats_conserve g r (by rw [frame])
    have conserved := (SpellConservation.damage g r target amount typed).2
    have seat : ∀ i : Fin 2, (InteractionInventory.seatCards r.seats.val[i.val]).Perm
        (InteractionInventory.seatCards g.seats.val[i.val]) := by
      intro i
      simpa only [InteractionInventory.seatCards,SpellDestroy.seatInventory,
        SpellPhysical.filter_eq g stable.plain.1 i,SpellPhysical.filter_eq r afterPlain.1 i] using conserved i
    intro player
    cases player
    · exact seat 0
    · exact seat 1
  exact ⟨⟨ActivatedResolutionInvariant.identities g r stable.fresh nextId keys,
    ActivatedResourceResolution.damage g r target amount typed stable.resource,
    SpellTemporaryBounds.damage 320 g r target amount typed stable.temporary,
    ActivatedDamageBound.damage g r target amount typed stable.fresh stable.lands,afterPlain⟩,
    inventory,objects,SpellAllocation.damage g r target amount typed,
    ActivatedPotentialResolution.damage g r target amount typed⟩

theorem effects (g r : Game) (choices : Targets) (first second : U16)
    (ready : InteractionEffects.Ready g (first.val + second.val)) (stable : Stable g)
    (effect : InteractionEffects.Effects g choices first second r) : Stable r ∧ Frame g r := by
  cases choices with
  | None =>
    subst r
    exact ⟨stable,fun _ => List.Perm.refl _,fun _ => List.Sublist.refl _,fun _ => rfl,fun _ => le_refl _⟩
  | One a => exact target g r a first (targets g _ ready) stable effect
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    have head := target g middle a first (targets g _ ready) stable one
    have remaining := InteractionEffects.effect_ready g middle a first second.val ready one
    have tail := target middle r b second (targets middle _ remaining) head.1 two
    exact ⟨tail.1,fun p => (tail.2.inventory p).trans (head.2.inventory p),fun i => (tail.2.objects i).trans (head.2.objects i),
      fun i => (tail.2.remaining i).trans (head.2.remaining i),
      fun i => le_trans (tail.2.credits i) (head.2.credits i)⟩

#print axioms target
#print axioms effects
end ActivatedDamageEffects
