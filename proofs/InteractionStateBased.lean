import AdvancedDeaths
import InteractionDamageResolution

open Aeneas Aeneas.Std mtg_engine

namespace InteractionStateBased

/-- A stable battlefield is unchanged by the actual state-based removal pass. -/
@[step] theorem stable_unchanged (s : Seat) (dt : Array Bool 240#usize)
    (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52)
    (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      PermanentToughness.Bounds p)
    (stable : ∀ p ∈ s.board.val, AdvancedDeaths.dead dt p = false) :
    Seat.remove_lethal s dt ⦃ r => r = s ⦄ := by
  step with AdvancedDeaths.remove_checked s dt hb hg hc hi ht
    as ⟨r, hl, hh, hlib, hgrave, hboard⟩
  have halive : AdvancedDeaths.survivors dt s.board.val = s.board.val := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp [stable p hp]
  have hdead : AdvancedDeaths.deaths dt s.board.val = [] := by
    unfold AdvancedDeaths.deaths
    have he : List.filter (fun p => AdvancedDeaths.dead dt p && p.token.isNone) s.board.val = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      simp [stable p hp]
    rw [he]
    rfl
  have hg' : r.graveyard = s.graveyard := (alloc.vec.Vec.eq_iff _ _).mpr (by simpa [hdead] using hgrave)
  have hb' : r.board = s.board := (alloc.vec.Vec.eq_iff _ _).mpr (hboard.trans halive)
  cases r
  cases s
  simp_all

/-- Actual removal preserves the finite battlefield conditions used by target
    lookup and subsequent removal, and leaves no lethal survivor. -/
@[step] theorem removal_preserves (s : Seat) (dt : Array Bool 240#usize)
    (budget : s.board.length + s.graveyard.length ≤ 40)
    (physical : ∀ p ∈ s.board.val, p.token = none)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52)
    (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      PermanentToughness.Bounds p)
    (hu : ∀ p ∈ s.board.val, ∀ q ∈ s.board.val, p.id = q.id → p = q) :
    Seat.remove_lethal s dt ⦃ r =>
      r.board.length + r.graveyard.length = s.board.length + s.graveyard.length ∧
      (∀ p ∈ r.board.val, p.card.val < 52) ∧
      (∀ p ∈ r.board.val, p.id.val < 80) ∧
      (∀ p ∈ r.board.val, ∀ q ∈ r.board.val, p.id = q.id → p = q) ∧
      (∀ p ∈ r.board.val, AdvancedDeaths.dead dt p = false) ∧
      (Seat.remove_lethal r dt ⦃ next => next = r ⦄) ⦄ := by
  have hb : s.board.length ≤ 40 := by omega
  have hg : s.graveyard.length ≤ 40 := by omega
  step with AdvancedDeaths.remove_checked s dt hb hg hc hi ht
    as ⟨r, hl, hh, hlib, hgrave, hboard⟩
  have origin : ∀ p ∈ r.board.val, p ∈ s.board.val ∧ AdvancedDeaths.dead dt p = false := by
    intro p hp
    rw [hboard] at hp
    exact (AdvancedDeaths.survivor_origin dt s.board.val p).mp hp
  have cards : ∀ p ∈ r.board.val, p.card.val < 52 := fun p hp => hc p (origin p hp).1
  have ids : ∀ p ∈ r.board.val, p.id.val < 80 := fun p hp => hi p (origin p hp).1
  have unique : ∀ p ∈ r.board.val, ∀ q ∈ r.board.val, p.id = q.id → p = q :=
    fun p hp q hq he => hu p (origin p hp).1 q (origin q hq).1 he
  have stable : ∀ p ∈ r.board.val, AdvancedDeaths.dead dt p = false := fun p hp => (origin p hp).2
  have allPhysical : s.board.val.filter (fun p => p.token.isNone) = s.board.val := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp [physical p hp]
  have survivorsPhysical : (AdvancedDeaths.survivors dt s.board.val).filter (fun p => p.token.isNone) = AdvancedDeaths.survivors dt s.board.val := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp [physical p ((AdvancedDeaths.survivor_origin dt s.board.val p).mp hp).1]
  have count := (AdvancedDeaths.partition dt s.board.val).length_eq
  rw [allPhysical,survivorsPhysical] at count
  simp only [List.length_append, List.length_map] at count
  have total : r.board.length + r.graveyard.length = s.board.length + s.graveyard.length := by
    change r.board.val.length + r.graveyard.val.length = s.board.val.length + s.graveyard.val.length
    rw [hboard, hgrave, List.length_append]
    omega
  have rb : r.board.length ≤ 40 := by omega
  have rg : r.graveyard.length ≤ 40 := by omega
  have fixed := stable_unchanged r dt rb rg cards ids (fun p hp => ht p (origin p hp).1) stable
  exact ⟨total, cards, ids, unique, stable, fixed⟩

end InteractionStateBased
