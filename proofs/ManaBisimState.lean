import ManaPriorityTransport

open Aeneas Aeneas.Std mtg_engine
namespace ManaBisim
open ManaObservation ManaView

theorem symm {g h} (e : Same g h) : Same h g := by
  constructor
  · exact e.actor.symm
  · exact e.active.symm
  · exact e.turn.symm
  · exact e.phase.symm
  · exact e.rng.symm
  · exact e.nextId.symm
  · exact e.land.symm
  · exact e.combat.symm
  · exact e.kept.symm
  · exact e.declarations.symm
  · exact e.mulligans.symm
  · exact e.bottom.symm
  · exact e.outcome.symm
  · intro p; exact (e.life p).symm
  · intro p; exact (e.hand p).symm
  · intro p; exact (e.library p).symm
  · intro p; exact (e.graveyard p).symm
  · intro p; exact ⟨(e.boards p).1.symm,(e.boards p).2.symm⟩
  · intro p; exact ⟨(e.colors p).1.symm,fun color => ((e.colors p).2 color).symm⟩
  · exact e.first_step.symm
  · exact e.early.symm
  · exact e.priority_point.symm
  · exact e.priority.symm
  · exact e.mana.symm
  · exact e.stack.symm
  · exact e.triggers.symm

theorem seat_eq {s t : Seat} (hl : s.life = t.life) (hh : s.hand = t.hand)
    (hlib : s.library = t.library) (hg : s.graveyard = t.graveyard) (hb : s.board = t.board) : s = t := by
  cases s; cases t
  simp only [Seat.mk.injEq]
  exact ⟨hl,hh,hlib,hg,hb⟩

theorem game_eq {g h} (e : Same g h)
    (hb : ∀ p, (TurnCleanup.seatAt g p).board = (TurnCleanup.seatAt h p).board) : g = h := by
  have hs : ∀ p, TurnCleanup.seatAt g p = TurnCleanup.seatAt h p := by
    intro p
    exact seat_eq (e.life p) (e.hand p) (e.library p) (e.graveyard p) (hb p)
  have he : g.seats = h.seats := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hib : i < 2 := by scalar_tac
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exact hs .One
      · exact hs .Two
  cases g; cases h
  simp only [Game.mk.injEq]
  exact ⟨he,e.active,e.actor,e.turn,e.phase,e.rng,e.nextId,e.land,e.priority_point,e.mana,e.stack,e.triggers,e.priority,e.combat,e.first_step,e.early,
    e.kept,e.declarations,e.mulligans,e.bottom,e.outcome⟩

theorem opening_eq {decks g h} (e : Same g h) (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Mulligan ∨ g.phase = .Bottom) (ho : g.outcome = none) : g = h := by
  have hi := (hg ho).opening hp
  apply game_eq e
  intro p
  have hb := (hi.seats (OpeningTransition.actorFin p)).board
  simp only [OpeningTransition.actor_get] at hb
  have he := (e.boards p).1
  change (TurnCleanup.seatAt g p).board.val = [] at hb
  simp only [ManaGame.boardAt,hb,board,List.map_nil,List.nil_eq,List.map_eq_nil_iff] at he
  apply alloc.vec.Vec.ext
  exact hb.trans he.symm

end ManaBisim
