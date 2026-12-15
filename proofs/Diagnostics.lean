import Composition

open Aeneas Aeneas.Std mtg_engine

namespace Diagnostics
open Mana

/-- The next ID is fresh against precisely the prefix already inspected. -/
theorem fresh (initial : List U8) (board : List Permanent)
    (hn : (initial ++ board.map Permanent.id).Nodup) (i : Nat) (hi : i < board.length) :
    board[i].id ∉ initial ++ (board.take i).map Permanent.id := by
  have he : initial ++ board.map Permanent.id =
      (initial ++ (board.take i).map Permanent.id) ++
        board[i].id :: (board.drop (i+1)).map Permanent.id := by
    rw [← List.map_cons,← List.drop_eq_getElem_cons hi,List.append_assoc,← List.map_append]
    simp [List.append_assoc]
  rw [he] at hn
  have hd := (List.nodup_append.mp hn).2.2
  intro hm
  exact hd _ hm _ (by simp) rfl

/-- Total diagnostic traversal of a supported nonlethal board. The decreasing
measure is the number of uninspected permanents; the ID vector is bounded by 80. -/
@[step] theorem loop_checked (board : alloc.vec.Vec Permanent) (initial : alloc.vec.Vec U8)
    (hb : board.length ≤ 40) (hsize : initial.length + board.length ≤ 80)
    (hn : (initial.val ++ board.val.map Permanent.id).Nodup)
    (hv : ∀ p ∈ board.val, p.id.val < 80 ∧ p.card.val < 34 ∧
      (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.damage.val < (facts p.card).toughness.val)) :
    Seat.check_invariants_loop board initial 0#usize ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = initial.val ++ board.val.map Permanent.id ⦄ := by
  unfold Seat.check_invariants_loop
  apply loop.spec_decr_nat
    (fun x => board.length - x.2.val)
    (fun x => x.2.val ≤ board.length ∧
      x.1.val = initial.val ++ (board.val.take x.2.val).map Permanent.id)
  · rintro ⟨ids,i⟩ ⟨hi,hids⟩
    dsimp only at hi hids
    unfold Seat.check_invariants_loop.body
    by_cases hlt : i < alloc.vec.Vec.len board
    · have hidx : i.val < board.val.length := by scalar_tac
      simp only [hlt,↓reduceIte]
      step as ⟨p,hp⟩
      have hgood := hv p (by rw [hp]; exact List.getElem_mem _)
      have hid : ¬ p.id ≥ 80#u8 := by scalar_tac
      have hfresh : p.id ∉ ids.val := by rw [hids,hp]; exact fresh _ _ hn _ hidx
      have hidlen : ids.length < 80 := by
        have he := congrArg List.length hids
        simp only [List.length_append,List.length_map,List.length_take] at he
        change ids.length = _ at he
        simp only [alloc.vec.Vec.length] at *
        omega
      simp only [clone_permanent,bind_ok,hid,↓reduceIte]
      rw [CombatMenus.contains_ids]
      simp only [alloc.vec.Vec.deref,Slice.from_val,hfresh,decide_false,bind_ok,Bool.false_eq_true,↓reduceIte]
      step as ⟨next,hnext⟩
      rw [land_refines p.card hgood.2.1]
      simp only [bind_ok]
      by_cases hl : p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19
      · simp only [hl,decide_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        simp only [hnext,hids,hj,List.take_succ_eq_append_getElem hidx,
          List.map_append,List.map_singleton,List.append_assoc,hp]
      · have hd : p.damage.val < (facts p.card).toughness.val := by tauto
        rw [if_neg (by simpa using hl)]
        rw [facts_refines p.card hgood.2.1]
        simp only [bind_ok]
        rw [Foundation.engine_lethal_refines]
        simp only [bind_ok,MtgSpec.lethal]
        have hdead : ¬ (facts p.card).toughness.val ≤ p.damage.val := by omega
        simp only [hdead,decide_false,Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        simp only [hnext,hids,hj,List.take_succ_eq_append_getElem hidx,
          List.map_append,List.map_singleton,List.append_assoc,hp]
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have hend : i.val = board.val.length := by scalar_tac
      exact ⟨True.intro,by simpa [hend] using hids⟩
  · simp

@[step] theorem seat_checked (s : Seat) (ids : alloc.vec.Vec U8)
    (hc : s.hand.length + s.library.length + s.board.length + s.graveyard.length = 40)
    (hsize : ids.length + s.board.length ≤ 80)
    (hn : (ids.val ++ s.board.val.map Permanent.id).Nodup)
    (hv : ∀ p ∈ s.board.val, p.id.val < 80 ∧ p.card.val < 34 ∧
      (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.damage.val < (facts p.card).toughness.val)) :
    Seat.check_invariants s ids ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = ids.val ++ s.board.val.map Permanent.id ⦄ := by
  have hh : s.hand.length ≤ 40 := by omega
  have hlib : s.library.length ≤ 40 := by omega
  have hb : s.board.length ≤ 40 := by omega
  have hg : s.graveyard.length ≤ 40 := by omega
  unfold Seat.check_invariants
  step as ⟨n1,h1⟩
  step as ⟨n2,h2⟩
  step as ⟨n3,h3⟩
  have he : n3 = 40#usize := by apply UScalar.eq_of_val_eq; scalar_tac
  simp only [he,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  exact loop_checked s.board ids hb hsize hn hv

open TurnCleanup in
theorem seat_properties {decks g} (h : DeploymentInvariant.Inv decks g) (player : Player) :
    let s := seatAt g player
    (s.hand.length + s.library.length + s.board.length + s.graveyard.length = 40) ∧
    s.life.val ≤ 20 + 400*g.turn.val ∧
    ∀ p ∈ s.board.val, p.id.val < 80 ∧ p.card.val < 34 ∧
      (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.damage.val < (facts p.card).toughness.val) := by
  have hs := h.valid.1 (TwoDeck.player player)
  have hc := hs.1.length_eq
  rw [DeploymentState.deck_length] at hc
  simp only [TwoDeck.abstract,TwoDeck.seat,TwoDeck.allCards,List.length_append,List.length_map] at hc
  have hl := (AdvancedClock.abstract_clock g).mp h.clock |>.1 player
  have hceil := AdvancedClock.ceiling_bound g h.valid.2.2.2.2.1
  refine ⟨by dsimp [seatAt]; omega,Nat.le_trans hl hceil,?_⟩
  intro p hp
  have hv := hs.2.2.2.2.2.2 (TwoDeck.permanent p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  refine ⟨CombatSnapshot.board_id_bound h player p hp,hv.1,?_⟩
  rw [AdvancedTrample.toughness_facts p.card hv.1]
  simpa only [TwoDeck.permanent,TwoDeck.land,or_assoc] using hv.2.2

open TurnCleanup in
theorem ids_unique {decks g} (h : DeploymentInvariant.Inv decks g) :
    ((seatAt g .One).board.val.map Permanent.id ++
      (seatAt g .Two).board.val.map Permanent.id).Nodup := by
  apply List.Nodup.of_map (f := UScalar.val)
  simpa [TwoDeck.boardIds,TwoDeck.abstract,TwoDeck.seat,TwoDeck.permanent,
    seatAt,TwoDeck.atPlayer,TwoDeck.player,List.map_append,List.map_map,Function.comp_def]
    using h.valid.2.1

/-- The runtime diagnostic accepts every state in the preserved rules domain.
It is a consequence of the proof invariant, never its definition. -/
theorem game_checked {decks g} (h : InterfaceSafety.Domain decks g) :
    Game.check_invariants g ⦃ r => r = .Ok () ⦄ := by
  have p0 := seat_properties h.state.toInv .One
  have p1 := seat_properties h.state.toInv .Two
  have hn := ids_unique h.state.toInv
  have hb := (TurnBounds.card_bounds h.state).2
  have hc := (TurnBounds.card_bounds h.state).1
  have ht := (TurnBounds.turn_bound h.state).1
  unfold Game.check_invariants
  step as ⟨s0,hs0⟩
  have he0 : s0 = TurnCleanup.seatAt g .One := by
    simpa [TurnCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player] using hs0
  simp only [← hs0,he0]
  step with seat_checked (TurnCleanup.seatAt g .One) (alloc.vec.Vec.new U8)
    p0.1 (by simpa [alloc.vec.Vec.new] using Nat.le_trans ((hb .One).2.2.2) (by decide : 40 ≤ 80))
    (by simpa [alloc.vec.Vec.new] using (List.nodup_append.mp hn).1) p0.2.2
    as ⟨r0,ids,h0,hids⟩
  simp only [h0,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  step as ⟨s1,hs1⟩
  have he1 : s1 = TurnCleanup.seatAt g .Two := by
    simpa [TurnCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player] using hs1
  simp only [← hs1,he1]
  have hi : ids.length = (TurnCleanup.seatAt g .One).board.length := by
    have he := congrArg List.length hids
    simpa [alloc.vec.Vec.new] using he
  step with seat_checked (TurnCleanup.seatAt g .Two) ids p1.1
    (by rw [hi]; have := (hb .One).2.2.2; have := (hb .Two).2.2.2; omega)
    (by simpa [hids,alloc.vec.Vec.new] using hn) p1.2.2 as ⟨r1,ids1,h1,hids1⟩
  have hn80 : ¬ g.next_id > 80#u8 := by scalar_tac
  have ht83 : ¬ g.turn > 83#u16 := by scalar_tac
  simp only [h1,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,hn80,ht83,↓reduceIte]
  step as ⟨scaled,hscaled⟩
  step as ⟨ceiling,hceiling⟩
  have hl0 : ¬ (TurnCleanup.seatAt g .One).life > ceiling := by have := p0.2.1; scalar_tac
  simp only [hl0,↓reduceIte]
  step as ⟨ceiling1,hceiling1⟩
  have hl1 : ¬ (TurnCleanup.seatAt g .Two).life > ceiling1 := by have := p1.2.1; scalar_tac
  simp [hl1]

/-- No caller supplies a diagnostic precondition after initialization. -/
theorem initialized_checked (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks
        let after ← InterfaceReplay.replay g xs
        Game.check_invariants after) ⦃ r => r = .Ok () ⦄ := by
  step with Composition.initial_refines seed decks as ⟨g,hi,hg⟩
  step with Composition.history_refines hg xs as ⟨after,hh,ha⟩
  exact game_checked ha

end Diagnostics
