import SharedDiagnosticLoop
import SharedDiagnosticStack
import SharedGlobalReplay
import Diagnostics

open Aeneas Aeneas.Std mtg_engine
namespace SharedDiagnostics
open Mana

@[step] theorem seat_checked (s : Seat) (ids : alloc.vec.Vec U8) (stacked : Usize)
    (hc : s.hand.length + s.library.length + TokenInventory.count s.board.val + s.graveyard.length + stacked.val = 40)
    (hsize : ids.length + s.board.length ≤ 240)
    (hn : (ids.val ++ s.board.val.map Permanent.id).Nodup)
    (hv : ∀ p ∈ s.board.val, p.id.val < 240 ∧ p.card.val < 60 ∧ PermanentToughness.Bounds p ∧
      (SharedStable.land p = true ∨ (p.damage.val : Int) < PermanentToughness.effective p)) :
    Seat.check_invariants s ids stacked ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = ids.val ++ s.board.val.map Permanent.id ⦄ := by
  have hh : s.hand.length ≤ 40 := by omega
  have hlib : s.library.length ≤ 40 := by omega
  have hb : s.board.length ≤ 240 := by omega
  have hg : s.graveyard.length ≤ 40 := by omega
  unfold Seat.check_invariants
  step as ⟨n1,h1⟩
  step with TokenInventory.counts_cards s as ⟨physicalCount,hcount⟩
  step as ⟨n2,h2⟩
  step as ⟨n3,h3⟩
  step as ⟨n4,h4⟩
  have he : n4 = 40#usize := by apply UScalar.eq_of_val_eq; scalar_tac
  simp only [he,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  exact SharedDiagnosticLoop.checked s.board ids hb hsize hn hv

structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  core : SharedSpendingCore.Core decks g
  bounds : ActivatedDiagnosticBounds.Valid g

open TurnCleanup in
theorem seat_properties {decks g} (h : Domain decks g) (player : Player) :
    let s := seatAt g player
    (s.hand.length + s.library.length + TokenInventory.count s.board.val + s.graveyard.length + InteractionStackCount.count g.stack.val player = 40) ∧
    s.life.val ≤ 20 + 400*g.turn.val ∧
    ∀ p ∈ s.board.val, p.id.val < 240 ∧ p.card.val < 60 ∧ PermanentToughness.Bounds p ∧
      (SharedStable.land p = true ∨ (p.damage.val : Int) < PermanentToughness.effective p) := by
  have total := SharedInventory.total decks g h.core.inventory player
  simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,List.length_map] at total
  have allocated : g.next_id.val ≤ 240 := by
    have bound := h.core.resources.2.1
    unfold TokenCapacity.Budget at bound
    omega
  have temporary := SharedTemporaryBounds.bounded decks g h.core.inventory h.core.temporary
  have counters := SharedObjectBounds.counter_bound g h.core.resources.2.2
  refine ⟨by
    dsimp only [seatAt,InteractionCleanup.seatAt,InteractionStackCount.count,
      TokenInventory.count,TokenInventory.physical,alloc.vec.Vec.length] at total ⊢
    simp only [show TokenInventory.physical = (fun p : Permanent => p.token.isNone) from rfl]
    omega,?_,?_⟩
  · cases player
    · exact h.bounds.life 0
    · exact h.bounds.life 1
  · intro p hp
    have member : p.id.val ∈ InteractionIdentity.ids g := by
      cases player <;> simp [InteractionIdentity.ids,List.mem_map] <;> aesop
    have ident := h.core.resources.1.below p.id.val member
    have facts : p.card.val < 60 ∧ SpellTemporaryBounds.Stats 18 p ∧ p.plus_one_counters.val ≤ 320 ∧
        (SharedStable.land p = true ∨ p.damage.val < (PermanentToughness.effective p).toNat) := by
      cases player
      · exact ⟨h.core.board 0 p hp,temporary 0 p hp,counters 0 p hp,h.core.stable 0 p hp⟩
      · exact ⟨h.core.board 1 p hp,temporary 1 p hp,counters 1 p hp,h.core.stable 1 p hp⟩
    have bounds := SharedCharacteristicBounds.toughness p facts.1 facts.2.2.1
      ⟨facts.2.1.2.2.1,by have := facts.2.1.2.2.2; omega⟩
    refine ⟨by omega,facts.1,bounds.1,?_⟩
    rcases facts.2.2.2 with land | alive
    · exact Or.inl land
    · right; omega

open TurnCleanup in
theorem ids_unique {decks g} (h : Domain decks g) :
    ((seatAt g .One).board.val.map Permanent.id ++
      (seatAt g .Two).board.val.map Permanent.id).Nodup := by
  apply List.Nodup.of_map (f := UScalar.val)
  simpa [InteractionIdentity.ids,seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player,
    List.map_append,List.map_map,Function.comp_def] using h.core.resources.1.unique

theorem game_checked {decks g} (h : Domain decks g) :
    Game.check_invariants g ⦃ r => r = .Ok () ⦄ := by
  have p0 := seat_properties h .One
  have p1 := seat_properties h .Two
  have hn := ids_unique h
  have hb := SharedObjectBounds.boards g h.core.resources.1 h.core.resources.2.1
  have hc := (show g.next_id.val ≤ 240 from by have := h.core.resources.2.1; unfold TokenCapacity.Budget at this; omega)
  have ht := h.bounds.turn
  have totalObjects := SharedObjectBounds.total g h.core.resources.1 h.core.resources.2.1
  have stackBound := (SharedPotential.capacity g h.core.spending h.core.events h.core.resources.2.1).1
  unfold Game.check_invariants
  step with SharedDiagnosticStack.counted g stackBound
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
    (by simpa [count0] using p0.1) (by simpa [alloc.vec.Vec.new,TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player] using hb 0)
    (by simpa [alloc.vec.Vec.new] using (List.nodup_append.mp hn).1) p0.2.2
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
    (by rw [hi]; exact totalObjects)
    (by simpa [hids,alloc.vec.Vec.new] using hn) p1.2.2 as ⟨r1,ids1,h1,hids1⟩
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


#print axioms game_checked
end SharedDiagnostics
