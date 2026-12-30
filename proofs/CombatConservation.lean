import CombatResolution
import CombatDeaths

open Aeneas Aeneas.Std mtg_engine

namespace CombatConservation
open AdvancedDeaths AdvancedResolve CombatMark

theorem partition (ps : List Permanent) :
    ((CombatDeaths.survivors ps).map Permanent.card ++ CombatDeaths.deaths ps).Perm (ps.map Permanent.card) := by
  induction ps with
  | nil => simp [CombatDeaths.survivors,CombatDeaths.deaths]
  | cons p ps ih =>
    cases hd : CombatDeaths.dead p
    · simpa [CombatDeaths.survivors,CombatDeaths.deaths,hd] using ih.cons p.card
    · simp only [CombatDeaths.survivors, CombatDeaths.deaths, List.filter_cons, hd, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.map_cons]
      apply List.Perm.trans List.perm_append_comm
      simpa [CombatDeaths.survivors,CombatDeaths.deaths] using (List.perm_append_comm.trans ih).cons p.card

theorem marked_cards {initial after damage} (h : Marked initial after damage) :
    after.board.val.map Permanent.card = initial.board.val.map Permanent.card := by
  have he := congrArg (List.map TwoDeck.Permanent.card) h.board
  simp only [List.map_map, Function.comp_def, TwoDeck.permanent, marked] at he
  apply List.ext_getElem
  · have hl := congrArg List.length h.board
    simpa using hl
  · intro i hi hj
    have hl : after.board.val.length = initial.board.val.length := by
      simpa using congrArg List.length h.board
    simp only [List.getElem_map] at *
    have he' := congrArg (fun xs => xs[i]?) he
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi),
      List.getElem?_eq_getElem (by simpa using hj), Option.map_some, Option.some.injEq] at he'
    scalar_tac

theorem killed_conserves {initial after dt} (h : Killed initial after dt) :
    (after.board.val.map Permanent.card ++ after.graveyard.val).Perm
      (initial.board.val.map Permanent.card ++ initial.graveyard.val) := by
  rw [h.board,h.graveyard]
  apply List.Perm.trans (List.Perm.append_left _ List.perm_append_comm)
  simpa only [List.append_assoc] using (AdvancedDeaths.partition_physical dt initial.board.val (fun p hp => (h.plain p hp).1)).append_right initial.graveyard.val

theorem seat_conserves {initial markedSeat after damage dt}
    (hm : Marked initial markedSeat damage) (hk : Killed markedSeat after dt) :
    (after.board.val.map Permanent.card ++ after.graveyard.val).Perm
      (initial.board.val.map Permanent.card ++ initial.graveyard.val) := by
  simpa [marked_cards hm, hm.graveyard] using killed_conserves hk

end CombatConservation
