import SharedStable
import SharedDamageBudget
import SpellLandPreservation

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandDamage
open InteractionCreatureTargets InteractionCreatureDamage

def board (g : Game) : List Permanent := g.seats[0].board.val ++ g.seats[1].board.val

def Lands (g : Game) : Prop := ∀ p ∈ board g, SharedStable.land p = true → p.damage.val = 0

theorem legal_creature {g filter id}
    (cards : ∀ p ∈ board g, p.card.val < 60)
    (legal : SpellTargets.legal g filter (.Creature id) = true) :
    InteractionTargets.legal g (.Creature id) = true := by
  have allowed (p : Permanent) (hp : p ∈ board g)
      (ha : SpellTargets.allowed filter p = true) : InteractionTargets.creature p = true := by
    have hl : (!SpellTargets.permanentLand p) = true := by
      simp only [SpellTargets.allowed,Bool.and_eq_true] at ha
      exact ha.1
    have same := Result.ok_injective ((SharedTargets.land_refines p.card (cards p hp)).symm.trans
      (Mana.expanded_land_refines p.card (cards p hp)))
    simp only [SpellTargets.permanentLand] at hl
    simp only [same] at hl
    simpa [InteractionTargets.creature,TwoDeck.land] using hl
  unfold SpellTargets.legal SpellTargets.found at legal
  change ((g.seats.val[0].board.val.find? (fun p => p.id == id)).orElse
    (fun _ => g.seats.val[1].board.val.find? (fun p => p.id == id))).any (SpellTargets.allowed filter) = true at legal
  change (match g.seats.val[0].board.val.find? (fun p => p.id == id) with
    | some p => InteractionTargets.creature p
    | none => match g.seats.val[1].board.val.find? (fun p => p.id == id) with
      | some p => InteractionTargets.creature p
      | none => false) = true
  cases first : g.seats.val[0].board.val.find? (fun p => p.id == id) with
  | some p =>
    simp only [first,Option.orElse_some,Option.any_some] at legal
    simp only [first]
    exact allowed p (List.mem_append_left _ (List.mem_of_find?_eq_some first)) legal
  | none =>
    simp only [first,Option.orElse_none] at legal ⊢
    cases second : g.seats.val[1].board.val.find? (fun p => p.id == id) with
    | none => simp [second] at legal
    | some p =>
      simp only [second,Option.any_some] at legal
      simp only [second]
      exact allowed p (List.mem_append_right _ (List.mem_of_find?_eq_some second)) legal

theorem legal_witness {g id} (legal : InteractionTargets.legal g (.Creature id) = true) :
    ∃ p ∈ board g, p.id = id ∧ SharedStable.land p = false := by
  change (match g.seats.val[0].board.val.find? (fun p => p.id == id) with
    | some p => InteractionTargets.creature p
    | none => match g.seats.val[1].board.val.find? (fun p => p.id == id) with
      | some p => InteractionTargets.creature p
      | none => false) = true at legal
  cases first : g.seats.val[0].board.val.find? (fun p => p.id == id) with
  | some p =>
    simp only [first] at legal
    refine ⟨p,List.mem_append_left _ (List.mem_of_find?_eq_some first),?_,?_⟩
    · simpa using List.find?_some first
    · cases token : p.token <;> simpa [InteractionTargets.creature,SharedStable.land,token] using legal
  | none =>
    simp only [first] at legal
    cases second : g.seats.val[1].board.val.find? (fun p => p.id == id) with
    | none => simp [second] at legal
    | some p =>
      simp only [second] at legal
      refine ⟨p,List.mem_append_right _ (List.mem_of_find?_eq_some second),?_,?_⟩
      · simpa using List.find?_some second
      · cases token : p.token <;> simpa [InteractionTargets.creature,SharedStable.land,token] using legal

theorem land_not_target {g id} (unique : (InteractionIdentity.ids g).Nodup)
    (legal : InteractionTargets.legal g (.Creature id) = true)
    (p : Permanent) (member : p ∈ board g) (land : SharedStable.land p = true) : p.id ≠ id := by
  intro same
  obtain ⟨q,hq,identity,creature⟩ := legal_witness legal
  have nodup : (board g |>.map (fun p => p.id.val)).Nodup := by
    simpa [board,InteractionIdentity.ids,List.map_append] using unique
  have eq := List.inj_on_of_nodup_map nodup member hq (congrArg UScalar.val (same.trans identity.symm))
  rw [← eq,land] at creature
  contradiction

theorem seat_lands {before after id amount} (h : SeatEffect before after id amount)
    (safe : ∀ p ∈ before.board.val, SharedStable.land p = true → p.id ≠ id)
    (bound : ∀ p ∈ before.board.val, SharedStable.land p = true → p.damage.val = 0) :
    ∀ p ∈ after.board.val, SharedStable.land p = true → p.damage.val = 0 := by
  intro p member land
  obtain ⟨old,origin,marked⟩ := seat_origin _ _ _ _ h p member
  have card : old.card.val = p.card.val := congrArg TwoDeck.Permanent.card marked
  have token : old.token = p.token := congrArg TwoDeck.Permanent.token marked
  have island : SharedStable.land old = true := by simpa only [SharedStable.land,card,token] using land
  have other := safe old origin island
  have damage := congrArg TwoDeck.Permanent.damage marked
  simp only [InteractionCreatureDamage.marked,TwoDeck.permanent,other,↓reduceIte,Nat.add_zero] at damage
  rw [← damage]
  exact bound old origin island

theorem one {g r target amount} (effect : SpellDamage.Effect g target amount r)
    (unique : (InteractionIdentity.ids g).Nodup)
    (cards : ∀ p ∈ board g, p.card.val < 60) (bound : Lands g) : Lands r := by
  cases target with
  | Player player =>
    obtain ⟨life,value,rfl⟩ := effect
    cases player <;> simpa [Lands,board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using bound
  | Creature id =>
    simp only [SpellDamage.Effect] at effect
    split at effect
    next legal =>
      have legal := legal_creature cards legal
      obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      have zero := seat_lands h0 (fun p hp hl => land_not_target unique legal p (List.mem_append_left _ hp) hl)
        (fun p hp hl => bound p (List.mem_append_left _ hp) hl)
      have one := seat_lands h1 (fun p hp hl => land_not_target unique legal p (List.mem_append_right _ hp) hl)
        (fun p hp hl => bound p (List.mem_append_right _ hp) hl)
      intro p member land
      have position : p ∈ s0.board.val ∨ p ∈ s1.board.val := by simpa [board,Array.set_val_eq] using member
      exact position.elim (fun hp => zero p hp land) (fun hp => one p hp land)
    next illegal => subst r; exact bound


#print axioms one
end SharedLandDamage
