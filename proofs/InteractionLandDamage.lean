import InteractionEffectFrames
import InteractionIdentity

open Aeneas Aeneas.Std mtg_engine
namespace InteractionLandDamage
open InteractionCreatureTargets InteractionCreatureDamage

def board (g : Game) : List Permanent := g.seats[0].board.val ++ g.seats[1].board.val

def Lands (g : Game) : Prop := ∀ p ∈ board g, TwoDeck.land p.card.val → p.damage.val ≤ 240

theorem ids_same {g r} (h : InteractionEffectFrames.Frames g r) : InteractionIdentity.ids r = InteractionIdentity.ids g := by
  have one := congrArg (List.map TwoDeck.Permanent.id) ((h.2 .One).2)
  have two := congrArg (List.map TwoDeck.Permanent.id) ((h.2 .Two).2)
  have eq0 : r.seats[0].board.val.map (fun p => p.id.val) = g.seats[0].board.val.map (fun p => p.id.val) := by
    simpa [TwoDeck.atPlayer,TwoDeck.player,List.map_map,Function.comp_def,InteractionEffectFrames.shape,TwoDeck.permanent] using one
  have eq1 : r.seats[1].board.val.map (fun p => p.id.val) = g.seats[1].board.val.map (fun p => p.id.val) := by
    simpa [TwoDeck.atPlayer,TwoDeck.player,List.map_map,Function.comp_def,InteractionEffectFrames.shape,TwoDeck.permanent] using two
  exact congrArg₂ List.append eq0 eq1

theorem legal_witness {g id} (physical : ∀ p ∈ board g, p.token = none) (legal : InteractionTargets.legal g (.Creature id) = true) :
    ∃ p ∈ board g, p.id = id ∧ ¬TwoDeck.land p.card.val := by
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
    · simpa [InteractionTargets.creature,TwoDeck.land,physical p (List.mem_append_left _ (List.mem_of_find?_eq_some first))] using legal
  | none =>
    simp only [first] at legal
    cases second : g.seats.val[1].board.val.find? (fun p => p.id == id) with
    | none => simp [second] at legal
    | some p =>
      simp only [second] at legal
      refine ⟨p,List.mem_append_right _ (List.mem_of_find?_eq_some second),?_,?_⟩
      · simpa using List.find?_some second
      · simpa [InteractionTargets.creature,TwoDeck.land,physical p (List.mem_append_right _ (List.mem_of_find?_eq_some second))] using legal

theorem land_not_target {g id} (physical : ∀ p ∈ board g, p.token = none) (unique : (InteractionIdentity.ids g).Nodup)
    (legal : InteractionTargets.legal g (.Creature id) = true)
    (p : Permanent) (member : p ∈ board g) (land : TwoDeck.land p.card.val) : p.id ≠ id := by
  intro same
  obtain ⟨q,hq,identity,creature⟩ := legal_witness physical legal
  have nodup : (board g |>.map (fun p => p.id.val)).Nodup := by
    simpa [board,InteractionIdentity.ids,List.map_append] using unique
  have eq := List.inj_on_of_nodup_map nodup member hq (congrArg UScalar.val (same.trans identity.symm))
  exact creature (eq ▸ land)

theorem seat_lands {before after id amount} (h : SeatEffect before after id amount)
    (safe : ∀ p ∈ before.board.val, TwoDeck.land p.card.val → p.id ≠ id)
    (bound : ∀ p ∈ before.board.val, TwoDeck.land p.card.val → p.damage.val ≤ 240) :
    ∀ p ∈ after.board.val, TwoDeck.land p.card.val → p.damage.val ≤ 240 := by
  intro p member land
  obtain ⟨old,origin,marked⟩ := seat_origin _ _ _ _ h p member
  have card : old.card.val = p.card.val := congrArg TwoDeck.Permanent.card marked
  have island : TwoDeck.land old.card.val := card ▸ land
  have other := safe old origin island
  have damage := congrArg TwoDeck.Permanent.damage marked
  simp only [InteractionCreatureDamage.marked,TwoDeck.permanent,other,↓reduceIte,Nat.add_zero] at damage
  rw [← damage]
  exact bound old origin island

theorem one {g r target amount} (effect : Effect g target amount r)
    (unique : (InteractionIdentity.ids g).Nodup) (physical : ∀ p ∈ board g, p.token = none) (bound : Lands g) : Lands r := by
  cases target with
  | Player player =>
    obtain ⟨life,value,rfl⟩ := effect
    cases player <;> simpa [Lands,board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using bound
  | Creature id =>
    simp only [Effect] at effect
    split at effect
    next legal =>
      obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      have zero := seat_lands h0 (fun p hp hl => land_not_target physical unique legal p (List.mem_append_left _ hp) hl)
        (fun p hp hl => bound p (List.mem_append_left _ hp) hl)
      have one := seat_lands h1 (fun p hp hl => land_not_target physical unique legal p (List.mem_append_right _ hp) hl)
        (fun p hp hl => bound p (List.mem_append_right _ hp) hl)
      intro p member land
      have position : p ∈ s0.board.val ∨ p ∈ s1.board.val := by simpa [board,Array.set_val_eq] using member
      exact position.elim (fun hp => zero p hp land) (fun hp => one p hp land)
    next illegal => subst r; exact bound

/-- Legal creature-target damage cannot mark a land sharing no object identity. -/
theorem effects {g r targets first second} (effect : InteractionEffects.Effects g targets first second r)
    (unique : (InteractionIdentity.ids g).Nodup) (physical : ∀ p ∈ board g, p.token = none) (bound : Lands g) : Lands r := by
  cases targets with
  | None => subst r; exact bound
  | One target => exact one effect unique physical bound
  | Two a b =>
    obtain ⟨middle,hfirst,hsecond⟩ := effect
    have same := ids_same (InteractionEffectFrames.one hfirst)
    have middlePhysical : ∀ p ∈ board middle, p.token = none := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨old,origin,shape⟩ := InteractionEffectFrames.origin (targets := .One a) (second := 0#u16) hfirst .One p hp
        have token := congrArg TwoDeck.Permanent.token shape
        change old.token = p.token at token
        rw [← token]
        exact physical old (List.mem_append_left _ origin)
      · obtain ⟨old,origin,shape⟩ := InteractionEffectFrames.origin (targets := .One a) (second := 0#u16) hfirst .Two p hp
        have token := congrArg TwoDeck.Permanent.token shape
        change old.token = p.token at token
        rw [← token]
        exact physical old (List.mem_append_right _ origin)
    exact one hsecond (same ▸ unique) middlePhysical (one hfirst unique physical bound)

end InteractionLandDamage
