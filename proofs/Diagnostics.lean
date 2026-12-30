import Composition
import InteractionStackCount
import ActivatedDiagnosticHistory
import TokenInventory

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
    (hv : ∀ p ∈ board.val, p.id.val < 80 ∧ p.card.val < 52 ∧
      (0 ≤ ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
       ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 25) ∧
      (TwoDeck.land p.card.val ∨ (p.damage.val : Int) < ((facts p.card).toughness.val : Int) + p.temporary.toughness.val))
    (plain : ∀ p ∈ board.val, p.token = none ∧ p.plus_one_counters.val = 0) :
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
      have physical := (plain p (by rw [hp]; exact List.getElem_mem _)).1
      have counters := (plain p (by rw [hp]; exact List.getElem_mem _)).2
      have hfresh : p.id ∉ ids.val := by rw [hids,hp]; exact fresh _ _ hn _ hidx
      have hidlen : ids.length < 80 := by
        have he := congrArg List.length hids
        simp only [List.length_append,List.length_map,List.length_take] at he
        change ids.length = _ at he
        simp only [alloc.vec.Vec.length] at *
        omega
      simp only [clone_permanent,bind_ok]
      step as ⟨index,hindex⟩
      have hid : ¬ index ≥ OBJECT_CAPACITY := by
        simp only [OBJECT_CAPACITY]
        scalar_tac
      simp only [hid,↓reduceIte]
      rw [CombatMenus.contains_ids]
      simp only [alloc.vec.Vec.deref,Slice.from_val,hfresh,decide_false,bind_ok,Bool.false_eq_true,↓reduceIte]
      step as ⟨next,hnext⟩
      rw [Mana.permanent_land_refines p hgood.2.1]
      simp only [physical,Option.isNone_none,Bool.true_and,bind_ok]
      by_cases hl : TwoDeck.land p.card.val
      all_goals simp only [TwoDeck.land] at hl
      · simp only [hl,decide_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        simp only [hnext,hids,hj,List.take_succ_eq_append_getElem hidx,
          List.map_append,List.map_singleton,List.append_assoc,hp]
      · have hd : (p.damage.val : Int) < ((facts p.card).toughness.val : Int) + p.temporary.toughness.val := hgood.2.2.2.resolve_left (by simpa only [TwoDeck.land] using hl)
        rw [if_neg (by simpa using hl)]
        have base := SpellRegistry.base_toughness p.card hgood.2.1
        have bounds := LegacyCharacteristics.toughness p physical counters (by omega)
          (by have := hgood.2.2.1; omega)
        step with PermanentToughness.lethal p (by have := hgood.2.1; omega) bounds as ⟨threshold,hthreshold⟩
        simp only [PermanentToughness.effective,PermanentToughness.printed,physical,Option.isSome_none,
          Bool.false_eq_true,↓reduceIte,counters,Nat.cast_zero,Int.add_zero] at hthreshold
        rw [Foundation.engine_lethal_refines]
        simp only [bind_ok,MtgSpec.lethal]
        have hdead : ¬ threshold.val ≤ p.damage.val := by omega
        simp only [hdead,decide_false,Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        simp only [hnext,hids,hj,List.take_succ_eq_append_getElem hidx,
          List.map_append,List.map_singleton,List.append_assoc,hp]
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have hend : i.val = board.val.length := by scalar_tac
      exact ⟨True.intro,by simpa [hend] using hids⟩
  · simp

@[step] theorem seat_checked (s : Seat) (ids : alloc.vec.Vec U8) (stacked : Usize)
    (hc : s.hand.length + s.library.length + s.board.length + s.graveyard.length + stacked.val = 40)
    (hsize : ids.length + s.board.length ≤ 80)
    (hn : (ids.val ++ s.board.val.map Permanent.id).Nodup)
    (hv : ∀ p ∈ s.board.val, p.id.val < 80 ∧ p.card.val < 52 ∧
      (0 ≤ ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
       ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 25) ∧
      (TwoDeck.land p.card.val ∨ (p.damage.val : Int) < ((facts p.card).toughness.val : Int) + p.temporary.toughness.val))
    (plain : ∀ p ∈ s.board.val, p.token = none ∧ p.plus_one_counters.val = 0) :
    Seat.check_invariants s ids stacked ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = ids.val ++ s.board.val.map Permanent.id ⦄ := by
  have hh : s.hand.length ≤ 40 := by omega
  have hlib : s.library.length ≤ 40 := by omega
  have hb : s.board.length ≤ 40 := by omega
  have hg : s.graveyard.length ≤ 40 := by omega
  unfold Seat.check_invariants
  step as ⟨n1,h1⟩
  step with TokenInventory.counts_cards s as ⟨physicalCount,hcount⟩
  have all : s.board.val.filter TokenInventory.physical = s.board.val := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp [TokenInventory.physical,(plain p hp).1]
  simp only [TokenInventory.count,all] at hcount
  step as ⟨n2,h2⟩
  step as ⟨n3,h3⟩
  step as ⟨n4,h4⟩
  have he : n4 = 40#usize := by apply UScalar.eq_of_val_eq; scalar_tac
  simp only [he,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  exact loop_checked s.board ids hb hsize hn hv plain

structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  core : ActivatedInvariant.Domain decks g
  health : ActivatedHealthy.Valid g
  bounds : ActivatedDiagnosticBounds.Valid g

open TurnCleanup in
theorem seat_properties {decks g} (h : Domain decks g) (player : Player) :
    let s := seatAt g player
    (s.hand.length + s.library.length + s.board.length + s.graveyard.length + InteractionStackCount.count g.stack.val player = 40) ∧
    s.life.val ≤ 20 + 400*g.turn.val ∧
    ∀ p ∈ s.board.val, p.id.val < 80 ∧ p.card.val < 52 ∧
      (0 ≤ ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
       ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 25) ∧
      (TwoDeck.land p.card.val ∨ (p.damage.val : Int) < ((facts p.card).toughness.val : Int) + p.temporary.toughness.val) := by
  have total := ActivatedInventory.seat_total decks g h.core.structural.inventory player
  have capacity := ActivatedBudget.capacity decks g h.core.structural.inventory h.core.structural.allocation
  have temporary := ActivatedResource.bounded decks g h.core.structural.inventory h.core.resource
  refine ⟨by simpa [seatAt,InteractionCleanup.seatAt,InteractionStackCount.count,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using total,?_,?_⟩
  · cases player
    · exact h.bounds.life 0
    · exact h.bounds.life 1
  · intro p hp
    have card := ActivatedAttack.board_cards decks g h.core.structural.inventory h.core.structural.legacy player p hp
    have member : p.id.val ∈ InteractionIdentity.ids g := by
      cases player <;> simp [InteractionIdentity.ids,List.mem_map] <;> aesop
    have ident := h.core.structural.identities.below p.id.val member
    have base := SpellRegistry.base_toughness p.card card
    have stats : SpellTemporaryBounds.Stats 18 p := by
      cases player
      · exact temporary 0 p hp
      · exact temporary 1 p hp
    have alive : ActivatedHealthy.Object p := by
      cases player
      · exact h.health 0 p hp
      · exact h.health 1 p hp
    simp only [SpellTemporaryBounds.Stats] at stats
    refine ⟨by omega,card,⟨by omega,by omega⟩,?_⟩
    have plain : p.token = none ∧ p.plus_one_counters.val = 0 := by
      cases player
      · exact ⟨h.core.plain.1 0 p hp,Nat.eq_zero_of_le_zero (h.core.plain.2 0 p hp)⟩
      · exact ⟨h.core.plain.1 1 p hp,Nat.eq_zero_of_le_zero (h.core.plain.2 1 p hp)⟩
    have legacy := (ActivatedHealthy.legacy_object p plain.1 plain.2).mp alive
    rcases legacy.2 with land | nonlethal
    · exact Or.inl land
    · right; omega

open TurnCleanup in
theorem ids_unique {decks g} (h : Domain decks g) :
    ((seatAt g .One).board.val.map Permanent.id ++
      (seatAt g .Two).board.val.map Permanent.id).Nodup := by
  apply List.Nodup.of_map (f := UScalar.val)
  simpa [InteractionIdentity.ids,seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player,
    List.map_append,List.map_map,Function.comp_def] using h.core.structural.identities.unique

/-- The runtime diagnostic accepts every state in the preserved rules domain.
It is a consequence of the proof invariant, never its definition. -/
theorem game_checked {decks g} (h : Domain decks g) :
    Game.check_invariants g ⦃ r => r = .Ok () ⦄ := by
  have p0 := seat_properties h .One
  have p1 := seat_properties h .Two
  have hn := ids_unique h
  have hb := ActivatedAttack.board_bound decks g h.core.structural.inventory
  have hc := ActivatedBudget.capacity decks g h.core.structural.inventory h.core.structural.allocation
  have ht := h.bounds.turn
  have stackBound : g.stack.length ≤ 80 := by
    have budget := h.core.potential
    simp only [ActivatedPotential.Budget,ActivatedPotential.potential] at budget
    omega
  unfold Game.check_invariants
  step with InteractionStackCount.counted g stackBound
    as ⟨seats,turn,next,counts,seats_eq,turn_eq,next_eq,counted⟩
  subst seats turn next
  step as ⟨s0,hs0⟩
  have he0 : s0 = TurnCleanup.seatAt g .One := by
    simpa [TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player] using hs0
  simp only [← hs0,he0]
  step as ⟨n0,hn0⟩
  have count0 : n0.val = InteractionStackCount.count g.stack.val .One := by
    simpa [TwoDeck.atPlayer,TwoDeck.player,hn0] using counted .One
  step with seat_checked (TurnCleanup.seatAt g .One) (alloc.vec.Vec.new U8) n0
    (by simpa [count0] using p0.1) (by simpa [alloc.vec.Vec.new,TurnCleanup.seatAt,InteractionCleanup.seatAt] using Nat.le_trans (hb .One) (by decide : 40 ≤ 80))
    (by simpa [alloc.vec.Vec.new] using (List.nodup_append.mp hn).1) p0.2.2 (fun p hp => ⟨h.core.plain.1 0 p hp,Nat.eq_zero_of_le_zero (h.core.plain.2 0 p hp)⟩)
    as ⟨r0,ids,h0,hids⟩
  simp only [h0,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  step as ⟨s1,hs1⟩
  have he1 : s1 = TurnCleanup.seatAt g .Two := by
    simpa [TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player] using hs1
  simp only [← hs1,he1]
  have hi : ids.length = (TurnCleanup.seatAt g .One).board.length := by
    have he := congrArg List.length hids
    simpa [alloc.vec.Vec.new] using he
  step as ⟨n1,hn1⟩
  have count1 : n1.val = InteractionStackCount.count g.stack.val .Two := by
    simpa [TwoDeck.atPlayer,TwoDeck.player,hn1] using counted .Two
  step with seat_checked (TurnCleanup.seatAt g .Two) ids n1 (by simpa [count1] using p1.1)
    (by rw [hi]; have := hb .One; have := hb .Two; omega)
    (by simpa [hids,alloc.vec.Vec.new] using hn) p1.2.2 (fun p hp => ⟨h.core.plain.1 1 p hp,Nat.eq_zero_of_le_zero (h.core.plain.2 1 p hp)⟩) as ⟨r1,ids1,h1,hids1⟩
  simp only [h1,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  step as ⟨index,hindex⟩
  have hn80 : ¬ index > OBJECT_CAPACITY := by simp only [OBJECT_CAPACITY]; scalar_tac
  have ht83 : ¬ g.turn > 83#u16 := by scalar_tac
  simp only [h1,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,hn80,ht83,↓reduceIte]
  step as ⟨scaled,hscaled⟩
  step as ⟨ordinary,hordinary⟩
  step as ⟨ceiling,hceiling⟩
  have hl0 : ¬ (TurnCleanup.seatAt g .One).life > ceiling := by have := p0.2.1; scalar_tac
  simp only [hl0,↓reduceIte]
  step as ⟨ordinary1,hordinary1⟩
  step as ⟨ceiling1,hceiling1⟩
  have hl1 : ¬ (TurnCleanup.seatAt g .Two).life > ceiling1 := by have := p1.2.1; scalar_tac
  simp [hl1]

/-- No caller supplies a diagnostic precondition after initialization. -/
theorem initialized_checked (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks
        let after ← InterfaceReplay.replay g xs
        Game.check_invariants after) ⦃ r => r = .Ok () ⦄ := by
  step with WP.spec_and (ActivatedGlobal.initialized seed decks legacy)
    (WP.spec_and (ActivatedInvariant.initialized seed decks legacy)
      (WP.spec_and (ActivatedHealthyHistory.initialized_health seed decks) (ActivatedDiagnosticHistory.initialized_health seed decks)))
    as ⟨initial,domain,physical,healthy,bounds⟩
  step with WP.spec_and (ActivatedCoreHistory.history (OpeningRound.get decks) initial domain physical xs)
    (WP.spec_and (ActivatedHealthyHistory.history (OpeningRound.get decks) initial domain healthy xs)
      (ActivatedDiagnosticHistory.history (OpeningRound.get decks) initial domain bounds xs))
    as ⟨g,_,physical,_,healthy,_,bounds⟩
  exact game_checked ⟨physical,healthy,bounds⟩

#print axioms game_checked
#print axioms initialized_checked

end Diagnostics
