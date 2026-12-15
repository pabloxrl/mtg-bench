import CombatAccumulate

open Aeneas Aeneas.Std mtg_engine

namespace CombatResolution
open CombatSnapshot CombatMark CombatAccumulate CombatDeaths

structure Marked (initial after : Seat) (damage : Array U16 80#usize) : Prop where
  life : after.life = initial.life
  hand : after.hand = initial.hand
  library : after.library = initial.library
  graveyard : after.graveyard = initial.graveyard
  board : after.board.val.map TwoDeck.permanent = initial.board.val.map (marked damage)

theorem Marked.bound {initial after damage} (h : Marked initial after damage)
    (hb : initial.board.length ≤ 40) : after.board.length ≤ 40 := by
  have he := congrArg List.length h.board
  simp only [List.length_map] at he
  change after.board.val.length ≤ 40
  change initial.board.val.length ≤ 40 at hb
  omega

theorem Marked.cards {initial after damage} (h : Marked initial after damage)
    (hc : ∀ p ∈ initial.board.val, p.card.val < 32) :
    ∀ p ∈ after.board.val, p.card.val < 32 := by
  intro p hp
  have hm : TwoDeck.permanent p ∈ initial.board.val.map (marked damage) := by
    rw [← h.board]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  have hec := congrArg TwoDeck.Permanent.card he
  change q.card.val = p.card.val at hec
  rw [← hec]; exact hc q hq

/-- Ordered zone effect after all creatures have been marked from the same ledger. -/
structure Killed (initial after : Seat) : Prop where
  life : after.life = initial.life
  hand : after.hand = initial.hand
  library : after.library = initial.library
  graveyard : after.graveyard.val = initial.graveyard.val ++ deaths initial.board.val
  board : after.board.val = survivors initial.board.val

def hurtSeats (g : Game) (life : U16) : Array Seat 2#usize :=
  g.seats.set (OpeningTransition.actorIndex (Foundation.other g.active))
    { seatAt g (Foundation.other g.active) with life }

def Effect (g r : Game) : Prop :=
  ∃ (damage : Array U16 80#usize) (f life : U16) (m0 m1 out0 out1 : Seat),
    (∀ k < 80, amount damage k = hits g g.combat.length k) ∧
    f.val = face g g.combat.length ∧
    life.val = (seatAt g (Foundation.other g.active)).life.val - f.val ∧
    Marked (TwoDeck.atPlayer (hurtSeats g life) .one) m0 damage ∧
    Marked (TwoDeck.atPlayer (hurtSeats g life) .two) m1 damage ∧
    Killed m0 out0 ∧ Killed m1 out1 ∧
    r = { g with
      seats := (((hurtSeats g life).set 0#usize out0).set 1#usize out1)
      phase := .Main2
      combat := alloc.vec.Vec.new Combat
      outcome := if life = 0#u16 then some { winner := g.active, reason := .Life } else g.outcome }

theorem hurt_properties (g : Game) (life : U16) (p : Player) :
    let s := TwoDeck.atPlayer (hurtSeats g life) (TwoDeck.player p)
    s.board = (seatAt g p).board ∧ s.graveyard = (seatAt g p).graveyard := by
  cases ha : g.active <;> cases p <;>
    simp [hurtSeats, ha, seatAt, TwoDeck.atPlayer, TwoDeck.player, Foundation.other,
      OpeningTransition.actorIndex, Array.set_val_eq, List.getElem_set]

theorem overwrite_seats (ss : Array Seat 2#usize) (m0 m1 out0 out1 : Seat) :
    (((ss.set 0#usize m0).set 1#usize m1).set 0#usize out0).set 1#usize out1 =
      (ss.set 0#usize out0).set 1#usize out1 := by
  apply Aeneas.Std.Array.ext
  simp only [Array.set_val_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_set]
    split_ifs <;> rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
@[step] theorem resolve (g : Game) (h : Domain g)
    (hn : CombatPending.Next g none) :
    Game.advance_damage g ⦃ r => Effect g r ⦄ := by
  unfold Game.advance_damage
  step with CombatPending.pending_domain h.toDomain as ⟨pending, hpending⟩
  have he : pending = none := by
    cases pending with
    | none => rfl
    | some i =>
      obtain ⟨hi,c,hc,hp,_⟩ := hpending
      have hm : c ∈ g.combat.val := List.mem_of_getElem? hc
      exact False.elim (hn c hm hp)
  simp only [he, core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  step with accumulate g h as ⟨ss,active,actor,turn,rng,next,land,kept,decl,mull,bottom,outcome,damage,f,hss,ha,hactor,ht,hrng,hnext,hland,hkept,hdecl,hmull,hbottom,hout,hd,hf⟩
  subst ss active actor turn rng next land kept decl mull bottom outcome
  rw [Foundation.player_other_refines]
  simp only [bind_ok]
  rw [OpeningTransition.player_index_exact]
  simp only [bind_ok]
  have hdefbound := OpeningTransition.actor_index_bound (Foundation.other g.active)
  step as ⟨defender, hdef⟩
  have hdefeq : defender = seatAt g (Foundation.other g.active) := by
    cases ha : g.active <;> simpa [ha, seatAt, TwoDeck.atPlayer, TwoDeck.player,
      Foundation.other, OpeningTransition.actorIndex] using hdef
  rw [hdefeq]
  obtain ⟨life, hlife, hlval⟩ := Foundation.engine_life_refines
    (seatAt g (Foundation.other g.active)).life f
  rw [hlife]
  simp only [bind_ok]
  step as ⟨old, back, hold, hback⟩
  have hol : old = seatAt g (Foundation.other g.active) := by
    cases ha : g.active <;> simpa [ha, seatAt, TwoDeck.atPlayer, TwoDeck.player,
      Foundation.other, OpeningTransition.actorIndex] using hold
  rw [hol]
  simp only [hback]
  change (do
    let (s2, back1) ← Array.index_mut_usize (hurtSeats g life) 0#usize
    let s3 ← Seat.mark_damage s2 damage
    let a6 := back1 s3
    let (s4, back2) ← Array.index_mut_usize a6 1#usize
    let s5 ← Seat.mark_damage s4 damage
    let a7 := back2 s5
    let (s6, back3) ← Array.index_mut_usize a7 0#usize
    let s7 ← Seat.remove_lethal s6
    let a8 := back3 s7
    let (s8, back4) ← Array.index_mut_usize a8 1#usize
    let s9 ← Seat.remove_lethal s8
    let a9 := back4 s9
    let s10 ← Array.index_usize a9 (OpeningTransition.actorIndex (Foundation.other g.active))
    let o ← if s10.life = 0#u16 then Result.ok (some {winner := g.active, reason := Loss.Life}) else Result.ok g.outcome
    Result.ok {g with seats := a9, phase := .Main2, combat := alloc.vec.Vec.new Combat, outcome := o}) ⦃ r => Effect g r ⦄
  have hsafety : ∀ p, ∀ q ∈ (seatAt g p).board.val,
      q.damage.val + amount damage q.id.val ≤ 65535 := by
    intro p q hq
    have hb := hits_bound h g.combat.length q.id.val (by rfl)
    have hc := h.combat_bound
    have hm := h.marked_bound p q hq
    rw [hd q.id.val (h.ids p q hq)]
    omega
  step as ⟨s0, back0, hs0, hb0⟩
  have hboard0 : s0.board = (seatAt g .One).board := by
    simpa [hs0, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g life .One).1
  have hgrave0 : s0.graveyard = (seatAt g .One).graveyard := by
    simpa [hs0, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g life .One).2
  step with mark_checked s0 damage (by rw [hboard0]; exact h.boards .One)
    (by rw [hboard0]; exact h.ids .One) (by rw [hboard0]; exact hsafety .One) as ⟨m0, hm0life, hm0hand, hm0lib, hm0grave, hm0board⟩
  simp only [hb0]
  step as ⟨s1, back1, hs1, hb1⟩
  have hs1eq : s1 = (TwoDeck.atPlayer (hurtSeats g life) .two) := by
    simp [hs1, Array.set_val_eq, List.getElem_set, TwoDeck.atPlayer]
  have hboard1 : s1.board = (seatAt g .Two).board := by
    simpa [hs1eq, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g life .Two).1
  have hgrave1 : s1.graveyard = (seatAt g .Two).graveyard := by
    simpa [hs1eq, TwoDeck.atPlayer, TwoDeck.player] using (hurt_properties g life .Two).2
  step with mark_checked s1 damage (by rw [hboard1]; exact h.boards .Two)
    (by rw [hboard1]; exact h.ids .Two) (by rw [hboard1]; exact hsafety .Two) as ⟨m1, hm1life, hm1hand, hm1lib, hm1grave, hm1board⟩
  have hm0' : Marked s0 m0 damage := ⟨hm0life,hm0hand,hm0lib,hm0grave,hm0board⟩
  have hm1' : Marked s1 m1 damage := ⟨hm1life,hm1hand,hm1lib,hm1grave,hm1board⟩
  simp only [hb1]
  step as ⟨t0, back2, ht0, hb2⟩
  have ht0eq : t0 = m0 := by simp [ht0, Array.set_val_eq, List.getElem_set]
  rw [ht0eq]
  step with remove_checked m0 (hm0'.bound (by rw [hboard0]; exact h.boards .One))
    (by rw [hm0'.graveyard, hgrave0]; exact h.graves .One)
    (hm0'.cards (by rw [hboard0]; exact h.cards .One)) as ⟨out0, ho0life, ho0hand, ho0lib, ho0grave, ho0board⟩
  have hout0 : Killed m0 out0 := ⟨ho0life,ho0hand,ho0lib,ho0grave,ho0board⟩
  simp only [hb2]
  step as ⟨t1, back3, ht1, hb3⟩
  have ht1eq : t1 = m1 := by simp [ht1, Array.set_val_eq, List.getElem_set]
  rw [ht1eq]
  step with remove_checked m1 (hm1'.bound (by rw [hboard1]; exact h.boards .Two))
    (by rw [hm1'.graveyard, hgrave1]; exact h.graves .Two)
    (hm1'.cards (by rw [hboard1]; exact h.cards .Two)) as ⟨out1, ho1life, ho1hand, ho1lib, ho1grave, ho1board⟩
  have hout1 : Killed m1 out1 := ⟨ho1life,ho1hand,ho1lib,ho1grave,ho1board⟩
  simp only [hb3]
  step as ⟨last, hlast⟩
  have hlastlife : last.life = life := by
    cases ha : g.active <;>
      simp [hlast, Array.set_val_eq, List.getElem_set, OpeningTransition.actorIndex, Foundation.other,
        hout0.life, hout1.life, hm0'.life, hm1'.life, hs0, hs1eq, hurtSeats, ha, seatAt,
        TwoDeck.atPlayer, TwoDeck.player]
  rw [hlastlife]
  split <;> rename_i hbranch
  all_goals simp only [bind_ok, WP.spec_ok]
  all_goals
    refine ⟨damage,f,life,m0,m1,out0,out1,hd,hf,?_,?_,?_,?_,?_,?_⟩
    · exact hlval
    · simpa [hs0, TwoDeck.atPlayer] using hm0'
    · simpa [hs1eq] using hm1'
    · exact hout0
    · exact hout1
    · rw [overwrite_seats]
      simp only [hbranch, ↓reduceIte]

end CombatResolution
