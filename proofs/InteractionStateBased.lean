import AdvancedDeaths
import InteractionDamageResolution

open Aeneas Aeneas.Std mtg_engine

namespace InteractionStateBased

/-- A stable battlefield is unchanged by the actual state-based removal pass. -/
@[step] theorem stable_unchanged (s : Seat) (dt : Array Bool 80#usize)
    (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 34)
    (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (stable : ∀ p ∈ s.board.val, AdvancedDeaths.dead dt p = false) :
    Seat.remove_lethal s dt ⦃ r => r = s ⦄ := by
  step with AdvancedDeaths.remove_checked s dt hb hg hc hi
    as ⟨r, hl, hh, hlib, hgrave, hboard⟩
  have halive : AdvancedDeaths.survivors dt s.board.val = s.board.val := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp [stable p hp]
  have hdead : AdvancedDeaths.deaths dt s.board.val = [] := by
    unfold AdvancedDeaths.deaths
    have he : List.filter (AdvancedDeaths.dead dt) s.board.val = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      simp [stable p hp]
    simp [he]
  have hg' : r.graveyard = s.graveyard := (alloc.vec.Vec.eq_iff _ _).mpr (by simpa [hdead] using hgrave)
  have hb' : r.board = s.board := (alloc.vec.Vec.eq_iff _ _).mpr (hboard.trans halive)
  cases r
  cases s
  simp_all

end InteractionStateBased
