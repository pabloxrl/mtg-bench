import generated.MtgEngine

open Aeneas Aeneas.Std mtg_engine

namespace CounterSeats

def cleared (p : Permanent) : Permanent := {p with damage := 0#u16, temporary := spells.Temporary.NONE}
def ready (p : Permanent) : Permanent := {p with tapped := false, sick := false}
def mapPrefix (f : Permanent → Permanent) (ps : List Permanent) (n : Nat) :=
  ps.mapIdx (fun i p => if i < n then f p else p)

@[simp] theorem mapPrefix_length (f : Permanent → Permanent) (ps : List Permanent) (n : Nat) :
    (mapPrefix f ps n).length = ps.length := by simp [mapPrefix]

theorem mapPrefix_get (f : Permanent → Permanent) (ps : List Permanent) (n i : Nat)
    (hi : i < ps.length) :
    (mapPrefix f ps n)[i]'(by simpa using hi) = if i < n then f ps[i] else ps[i] := by
  simp [mapPrefix]

theorem mapPrefix_succ (f : Permanent → Permanent) (ps : List Permanent) (n : Nat)
    (hn : n < ps.length) :
    mapPrefix f ps (n+1) = (mapPrefix f ps n).set n (f ps[n]) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < ps.length := by simpa using hj1
    rw [mapPrefix_get f ps (n+1) j hj, List.getElem_set]
    by_cases hnj : n = j
    · subst j; simp
    · simp only [hnj, ↓reduceIte, mapPrefix_get f ps n j hj]
      have he : j < n+1 ↔ j < n := by omega
      simp [he]

theorem mapPrefix_end (f : Permanent → Permanent) (ps : List Permanent) :
    mapPrefix f ps ps.length = ps.map f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hn : i < ps.length := by simpa using hi
    simp [mapPrefix_get f ps ps.length i hn, hn]

@[step] theorem clear_loop (s : Seat) :
    Seat.clear_damage_loop s 0#usize ⦃ r =>
      r.1 = s.life ∧ r.2.1 = s.hand ∧ r.2.2.1 = s.library ∧ r.2.2.2.1 = s.graveyard ∧
      r.2.2.2.2.val = s.board.val.map cleared ⦄ := by
  have hb := s.board.property
  unfold Seat.clear_damage_loop
  apply loop.spec_decr_nat
    (fun x => s.board.length - x.2.val)
    (fun x => x.2.val ≤ s.board.length ∧ x.1.life = s.life ∧ x.1.hand = s.hand ∧
      x.1.library = s.library ∧ x.1.graveyard = s.graveyard ∧
      x.1.board.val = mapPrefix cleared s.board.val x.2.val)
  · rintro ⟨seat, i⟩ ⟨hi, hlife, hhand, hlib, hgrave, hboard⟩
    dsimp only at hi hlife hhand hlib hgrave hboard
    have hlen : seat.board.val.length = s.board.val.length := by rw [hboard]; simp
    unfold Seat.clear_damage_loop.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < seat.board.val.length := by scalar_tac
      have hiorig : i.val < s.board.val.length := by omega
      simp only [hlt, ↓reduceIte]
      step as ⟨p, back, hp, hback⟩
      have hpold : p = s.board.val[i.val] := by
        simpa [hboard, mapPrefix_get cleared s.board.val i.val i.val hiorig] using hp
      rw [hback]
      step as ⟨p1, back1, hp1, hback1⟩
      have hp1eq : p1 = {p with damage := 0#u16} := by
        simpa [alloc.vec.Vec.set_val_eq, hidx] using hp1
      step as ⟨next, hnext⟩
      refine ⟨by scalar_tac, hlife, hhand, hlib, hgrave, ?_, by scalar_tac⟩
      simp only [hback1, alloc.vec.Vec.set_val_eq, List.set_set, hboard, hnext]
      rw [mapPrefix_succ cleared s.board.val i.val hiorig]
      simp [cleared, hp1eq, hpold]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = s.board.val.length := by scalar_tac
      exact ⟨hlife, hhand, hlib, hgrave, by simpa [he, mapPrefix_end] using hboard⟩
  · simp [mapPrefix]
    apply List.ext_getElem <;> simp

@[step] theorem clear (s : Seat) :
    Seat.clear_damage s ⦃ r => r.life = s.life ∧ r.hand = s.hand ∧
      r.library = s.library ∧ r.graveyard = s.graveyard ∧
      r.board.val = s.board.val.map cleared ⦄ := by
  unfold Seat.clear_damage
  step with clear_loop s
  simp_all

@[step] theorem untap_loop (s : Seat) :
    Seat.untap_loop s 0#usize ⦃ r =>
      r.1 = s.life ∧ r.2.1 = s.hand ∧ r.2.2.1 = s.library ∧ r.2.2.2.1 = s.graveyard ∧
      r.2.2.2.2.val = s.board.val.map ready ⦄ := by
  have hb := s.board.property
  unfold Seat.untap_loop
  apply loop.spec_decr_nat
    (fun x => s.board.length - x.2.val)
    (fun x => x.2.val ≤ s.board.length ∧ x.1.life = s.life ∧ x.1.hand = s.hand ∧
      x.1.library = s.library ∧ x.1.graveyard = s.graveyard ∧
      x.1.board.val = mapPrefix ready s.board.val x.2.val)
  · rintro ⟨seat, i⟩ ⟨hi, hlife, hhand, hlib, hgrave, hboard⟩
    dsimp only at hi hlife hhand hlib hgrave hboard
    have hlen : seat.board.val.length = s.board.val.length := by rw [hboard]; simp
    unfold Seat.untap_loop.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < seat.board.val.length := by scalar_tac
      have hiorig : i.val < s.board.val.length := by omega
      simp only [hlt, ↓reduceIte]
      step as ⟨p, back, hp, hback⟩
      have hpold : p = s.board.val[i.val] := by
        simpa [hboard, mapPrefix_get ready s.board.val i.val i.val hiorig] using hp
      rw [hback]
      step as ⟨p1, back1, hp1, hback1⟩
      have hp1eq : p1 = {p with tapped := false} := by
        simpa [alloc.vec.Vec.set_val_eq, hidx] using hp1
      step as ⟨next, hnext⟩
      refine ⟨by scalar_tac, hlife, hhand, hlib, hgrave, ?_, by scalar_tac⟩
      simp only [hback1, alloc.vec.Vec.set_val_eq, List.set_set, hboard, hnext]
      rw [mapPrefix_succ ready s.board.val i.val hiorig]
      simp [ready, hp1eq, hpold]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = s.board.val.length := by scalar_tac
      exact ⟨hlife, hhand, hlib, hgrave, by simpa [he, mapPrefix_end] using hboard⟩
  · simp [mapPrefix]
    apply List.ext_getElem <;> simp

@[step] theorem untap (s : Seat) :
    Seat.untap s ⦃ r => r.life = s.life ∧ r.hand = s.hand ∧
      r.library = s.library ∧ r.graveyard = s.graveyard ∧
      r.board.val = s.board.val.map ready ⦄ := by
  unfold Seat.untap
  step with untap_loop s
  simp_all

/-- Cleanup expires the complete temporary layer state and preserves object identity. -/
theorem cleared_characteristics (p : Permanent) :
    (cleared p).id = p.id ∧ (cleared p).card = p.card ∧
    (cleared p).plus_one_counters = p.plus_one_counters ∧
    (cleared p).damage = 0#u16 ∧
    (cleared p).temporary.power = 0#i16 ∧
    (cleared p).temporary.toughness = 0#i16 ∧
    (cleared p).temporary.grants = keywords.Keywords.NONE := by
  simp [cleared, spells.Temporary.NONE]

/-- Untapping changes neither identity nor persistent counters. -/
theorem ready_counters (p : Permanent) :
    (ready p).id = p.id ∧ (ready p).plus_one_counters = p.plus_one_counters := by
  exact ⟨rfl, rfl⟩

#print axioms untap
#print axioms clear
#print axioms cleared_characteristics

end CounterSeats
