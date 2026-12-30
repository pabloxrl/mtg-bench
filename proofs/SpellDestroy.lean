import Mana
import SpellCharacteristics
import TriggerCatalog
import TokenDestruction

open Aeneas Aeneas.Std mtg_engine
namespace SpellDestroy

private theorem exact_result {α : Type} (m : Result α) (P : α → Prop)
    (h : m ⦃ r => P r ⦄) : ∃ value, m = .ok value ∧ P value := by
  cases m using Result.cases <;> simp_all


def owner (seat : Usize) : Player := if seat = 0#usize then .One else .Two

private theorem owner_refines (seat : Usize) :
    (if seat = 0#usize then (Result.ok Player.One) else Result.ok Player.Two) =
      .ok (owner seat) := by
  unfold owner
  split_ifs <;> rfl


def seatAt (g : Game) (seat : Usize) (hi : seat.val < 2) : Seat :=
  g.seats.val[seat.val]'(by rw [Array.property]; exact hi)

/-- Destruction selects object identity, independently of marked damage and toughness. -/
def removed (id : U8) (board : List Permanent) : List cards.Card :=
  (board.filter (fun p => p.id == id && p.token.isNone)).map Permanent.card

def retained (id : U8) (board : List Permanent) : List Permanent :=
  board.filter (fun p => !(p.id == id))

theorem partition (id : U8) (board : List Permanent) :
    (removed id board ++ ((retained id board).filter (fun p => p.token.isNone)).map Permanent.card).Perm
      ((board.filter (fun p => p.token.isNone)).map Permanent.card) := by
  induction board with
  | nil => simp [removed, retained]
  | cons p ps ih =>
    cases ht : p.token <;> cases he : p.id == id
    all_goals simp only [removed, retained, List.filter_cons, he, ht, Option.isNone_none,
      Option.isNone_some, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.map_cons]
    · apply List.Perm.trans List.perm_append_comm
      simpa [removed, retained] using (List.perm_append_comm.trans ih).cons p.card
    · exact ih.cons p.card
    · exact ih
    · exact ih

/-- The selected object goes to graveyard, with its immutable card identity;
    it is not appended to the survivor buffer. -/
@[step] theorem physical_matching_step (g : Game) (id : U8) (seat n : Usize)
    (survivors : alloc.vec.Vec Permanent)
    (hi : seat.val < 2)
    (hn : n.val < ((seatAt g seat hi)).board.length)
    (hb : ((seatAt g seat hi)).board.length ≤ 40)
    (hg : ((seatAt g seat hi)).graveyard.length < 80)
    (hit : (((seatAt g seat hi)).board.val[n.val]'hn).id = id)
    (hc : ∀ p ∈ (seatAt g seat hi).board.val, p.card.val < 52)
    (physical : ((seatAt g seat hi).board.val[n.val]).token = none) :
    spells.Game.destroy_target_loop0_loop0.body id seat (owner seat) g survivors n ⦃ r =>
      ∃ (grave : alloc.vec.Vec cards.Card) (next : Usize),
        grave.val = ((seatAt g seat hi)).graveyard.val ++
          [(((seatAt g seat hi)).board.val[n.val]'hn).card] ∧
        next.val = n.val + 1 ∧
        r = .cont ({g with seats := g.seats.set seat {((seatAt g seat hi)) with graveyard := grave}}, survivors, next) ⦄ := by
  unfold spells.Game.destroy_target_loop0_loop0.body
  step as ⟨s,hs⟩
  have he : s = (seatAt g seat hi) := by simpa [seatAt] using hs
  subst s
  have hlt : n < alloc.vec.Vec.len ((seatAt g seat hi)).board := by scalar_tac
  simp only [seatAt] at hlt
  simp only [hlt, ↓reduceIte]
  step as ⟨p,hp⟩
  have hep : p = ((seatAt g seat hi)).board.val[n.val]'hn := by simpa [seatAt] using hp
  rw [Mana.clone_permanent]
  have hcard := hc ((seatAt g seat hi).board.val[n.val]'hn) (List.getElem_mem _)
  simp only [seatAt] at hep hit hcard physical
  simp only [bind_ok, hep, hit, physical, Option.isNone_none, ↓reduceIte]
  rw [TriggerCatalog.capture_unchanged _ _ _ _ _ hcard]
  simp only [bind_ok]
  step as ⟨s,back,hs,hback⟩
  have he : s = (seatAt g seat hi) := by simpa [seatAt] using hs
  subst s
  step as ⟨grave,hgrave⟩
  step as ⟨next,hnext⟩
  exact ⟨grave,next,hgrave,hnext,by simp only [hback, seatAt]⟩

/-- Physical objects enter the graveyard; tokens disappear without copying their origin. -/
@[step] theorem matching_step (g : Game) (id : U8) (seat n : Usize)
    (survivors : alloc.vec.Vec Permanent) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (hb : (seatAt g seat hi).board.length ≤ 40)
    (hg : (seatAt g seat hi).graveyard.length < 80)
    (hit : ((seatAt g seat hi).board.val[n.val]).id = id)
    (hc : ∀ p ∈ (seatAt g seat hi).board.val, p.card.val < 52) :
    spells.Game.destroy_target_loop0_loop0.body id seat (owner seat) g survivors n ⦃ r =>
      ∃ (grave : alloc.vec.Vec cards.Card) (next : Usize),
        grave.val = (seatAt g seat hi).graveyard.val ++
          (if ((seatAt g seat hi).board.val[n.val]).token.isNone then
            [((seatAt g seat hi).board.val[n.val]).card] else []) ∧
        next.val = n.val + 1 ∧
        r = .cont ({g with seats := g.seats.set seat {seatAt g seat hi with graveyard := grave}}, survivors, next) ⦄ := by
  cases ht : ((seatAt g seat hi).board.val[n.val]).token with
  | none =>
    simpa only [ht, Option.isNone_none, ↓reduceIte] using
      physical_matching_step g id seat n survivors hi hn hb hg hit hc ht
  | some definition =>
    apply WP.spec_mono (TokenDestruction.matching_step g id seat n (owner seat) survivors hi hn hit
      (by change ((seatAt g seat hi).board.val[n.val]).token.isSome = true; simp [ht]))
    rintro r ⟨next,hnext,rfl⟩
    refine ⟨(seatAt g seat hi).graveyard,next,by simp [ht],hnext,?_⟩
    have restore : g.seats.set seat (seatAt g seat hi) = g.seats := by
      exact Array.set_getElem_eq g.seats seat (by simpa [Array.length] using hi)
    simp [restore]

/-- Unselected objects retain all dynamic state and survivor order. -/
@[step] theorem other_step (g : Game) (id : U8) (seat n : Usize)
    (survivors : alloc.vec.Vec Permanent) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (hb : (seatAt g seat hi).board.length ≤ 40) (hsurv : survivors.length < 80)
    (miss : ((seatAt g seat hi).board.val[n.val]'hn).id ≠ id) :
    spells.Game.destroy_target_loop0_loop0.body id seat (owner seat) g survivors n ⦃ r =>
      ∃ (kept : alloc.vec.Vec Permanent) (next : Usize),
        kept.val = survivors.val ++ [(seatAt g seat hi).board.val[n.val]'hn] ∧
        next.val = n.val + 1 ∧ r = .cont (g, kept, next) ⦄ := by
  unfold spells.Game.destroy_target_loop0_loop0.body
  step as ⟨s,hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  subst s
  have hlt : n < alloc.vec.Vec.len (seatAt g seat hi).board := by scalar_tac
  simp only [seatAt] at hlt
  simp only [hlt, ↓reduceIte]
  step as ⟨p,hp⟩
  have hep : p = (seatAt g seat hi).board.val[n.val]'hn := by simpa [seatAt] using hp
  rw [Mana.clone_permanent]
  simp only [seatAt] at hep miss
  simp only [bind_ok, hep, miss, ↓reduceIte]
  step as ⟨kept,hkept⟩
  step as ⟨next,hnext⟩
  exact ⟨kept,next,hkept,hnext,rfl⟩

def packed (g : Game) (survivors : alloc.vec.Vec Permanent) :=
  (g.seats, g.active, g.actor, g.turn, g.phase, g.rng, g.next_id,
    g.land_played, g.priority_point, g.mana, g.stack, g.triggers, g.priority, g.combat,
    g.first_damage_step, g.early_participants, g.kept, g.declarations,
    g.mulligans, g.bottom, g.outcome, survivors)

/-- The scan terminates without an additional mutation once all objects have
    been examined. -/
@[step] theorem finished (g : Game) (id : U8) (seat n : Usize)
    (survivors : alloc.vec.Vec Permanent) (hi : seat.val < 2)
    (hn : (seatAt g seat hi).board.length ≤ n.val) :
    spells.Game.destroy_target_loop0_loop0.body id seat (owner seat) g survivors n ⦃ r =>
      r = .done (packed g survivors) ⦄ := by
  unfold spells.Game.destroy_target_loop0_loop0.body
  step as ⟨s,hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  have hnot : ¬n < alloc.vec.Vec.len s.board := by rw [he]; scalar_tac
  simp only [hnot, ↓reduceIte, WP.spec_ok]
  rfl

/-- The target cannot remain among the survivors, including when absent. -/
theorem retained_excludes (id : U8) (board : List Permanent) :
    ∀ p ∈ retained id board, p.id ≠ id := by
  intro p hp
  simpa [retained] using (List.mem_filter.mp hp).2

theorem removed_succ (id : U8) (board : List Permanent) (p : Permanent) :
    removed id (board ++ [p]) = removed id board ++ (if p.id = id then (if p.token.isNone then [p.card] else []) else []) := by
  by_cases he : p.id = id <;> cases ht : p.token <;> simp [removed, he, ht]

theorem retained_succ (id : U8) (board : List Permanent) (p : Permanent) :
    retained id (board ++ [p]) = retained id board ++ (if p.id = id then [] else [p]) := by
  by_cases he : p.id = id <;> simp [retained, he]

def withGrave (g : Game) (seat : Usize) (hi : seat.val < 2) (grave : alloc.vec.Vec cards.Card) : Game :=
  {g with seats := g.seats.set seat {seatAt g seat hi with graveyard := grave}}

@[simp] theorem seat_grave (g : Game) (seat : Usize) (hi : seat.val < 2) (grave : alloc.vec.Vec cards.Card) :
    seatAt (withGrave g seat hi grave) seat hi = {seatAt g seat hi with graveyard := grave} := by
  simp [seatAt, withGrave, Array.set_val_eq, List.getElem_set]

theorem grave_twice (g : Game) (seat : Usize) (hi : seat.val < 2)
    (a b : alloc.vec.Vec cards.Card) :
    withGrave (withGrave g seat hi a) seat hi b = withGrave g seat hi b := by
  simp only [withGrave, seatAt, Array.set_val_eq, List.getElem_set_self]
  congr 1
  apply Aeneas.Std.Array.ext
  simp [Array.set_val_eq, List.set_set]

theorem grave_same (g : Game) (seat : Usize) (hi : seat.val < 2) :
    withGrave g seat hi (seatAt g seat hi).graveyard = g := by
  have he : g.seats.set seat (seatAt g seat hi) = g.seats := by
    apply Aeneas.Std.Array.ext
    simp [seatAt, Array.set_val_eq, List.set_getElem_self]
  change {g with seats := g.seats.set seat (seatAt g seat hi)} = g
  rw [he]

/-- The scan invariant records exact ordered prefixes, never an assumed
    successful removal result. -/
def Scan (g current : Game) (id : U8) (seat : Usize) (hi : seat.val < 2)
    (survivors : alloc.vec.Vec Permanent) (n : Nat) : Prop :=
  n ≤ (seatAt g seat hi).board.length ∧ ∃ grave : alloc.vec.Vec cards.Card,
    current = withGrave g seat hi grave ∧
    grave.val = (seatAt g seat hi).graveyard.val ++ removed id ((seatAt g seat hi).board.val.take n) ∧
    survivors.val = retained id ((seatAt g seat hi).board.val.take n)

set_option maxRecDepth 4096 in
@[step] theorem scan (g : Game) (id : U8) (seat : Usize) (hi : seat.val < 2)
    (hb : (seatAt g seat hi).board.length ≤ 40)
    (hg : (seatAt g seat hi).graveyard.length ≤ 40)
    (hc : ∀ p ∈ (seatAt g seat hi).board.val, p.card.val < 52) :
    spells.Game.destroy_target_loop0_loop0 g id seat (owner seat) (alloc.vec.Vec.new Permanent) 0#usize ⦃ r =>
      ∃ (grave : alloc.vec.Vec cards.Card) (survivors : alloc.vec.Vec Permanent),
        grave.val = (seatAt g seat hi).graveyard.val ++ removed id (seatAt g seat hi).board.val ∧
        survivors.val = retained id (seatAt g seat hi).board.val ∧
        r = packed (withGrave g seat hi grave) survivors ⦄ := by
  unfold spells.Game.destroy_target_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => (seatAt g seat hi).board.length - x.2.2.val)
    (fun x => Scan g x.1 id seat hi x.2.1 x.2.2.val)
  · rintro ⟨current,survivors,n⟩ ⟨hn,grave,hcurrent,hgrave,hsurv⟩
    dsimp only at hn hcurrent hgrave hsurv ⊢
    subst current
    have boardeq : (seatAt (withGrave g seat hi grave) seat hi).board = (seatAt g seat hi).board := by simp
    by_cases hlt : n.val < (seatAt g seat hi).board.length
    · have hprefix : (seatAt g seat hi).board.val.take (n.val+1) =
          (seatAt g seat hi).board.val.take n.val ++ [(seatAt g seat hi).board.val[n.val]'hlt] := by
        rw [List.take_add_one]
        simp only [List.getElem?_eq_getElem hlt, Option.toList_some]
      have hremoved : (removed id ((seatAt g seat hi).board.val.take n.val)).length ≤ n.val := by
        unfold removed
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
      have hretained : (retained id ((seatAt g seat hi).board.val.take n.val)).length ≤ n.val :=
        (List.length_filter_le _ _).trans (List.length_take_le _ _)
      by_cases hit : ((seatAt g seat hi).board.val[n.val]'hlt).id = id
      · apply WP.spec_mono (matching_step (withGrave g seat hi grave) id seat n survivors hi
          (by simpa using hlt) (by simpa using hb)
          (by simp only [seat_grave]; change grave.val.length < 80; rw [hgrave,List.length_append]; change (seatAt g seat hi).graveyard.val.length ≤ 40 at hg; omega)
          (by simpa using hit) (by simpa using hc))
        rintro result ⟨nextGrave,next,hnextGrave,hnext,rfl⟩
        simp only
        refine ⟨⟨by omega, nextGrave, ?_, ?_, ?_⟩, by omega⟩
        · exact grave_twice g seat hi grave nextGrave
        · rw [hnext,hprefix,removed_succ,if_pos hit]
          simp only [seat_grave] at hnextGrave
          rw [hgrave] at hnextGrave
          simpa only [List.append_assoc] using hnextGrave
        · rw [hnext,hprefix,retained_succ,if_pos hit,List.append_nil]
          exact hsurv
      · apply WP.spec_mono (other_step (withGrave g seat hi grave) id seat n survivors hi
          (by simpa using hlt) (by simpa using hb)
          (by change survivors.val.length < 80; rw [hsurv]; omega) (by simpa using hit))
        rintro result ⟨kept,next,hkept,hnext,rfl⟩
        simp only
        refine ⟨⟨by omega, grave, rfl, ?_, ?_⟩, by omega⟩
        · rw [hnext,hprefix,removed_succ,if_neg hit,List.append_nil]
          exact hgrave
        · rw [hnext,hprefix,retained_succ,if_neg hit]
          simp only [seat_grave] at hkept
          rw [hsurv] at hkept
          exact hkept
    · apply WP.spec_mono (finished (withGrave g seat hi grave) id seat n survivors hi (by rw [boardeq]; omega))
      intro result hr
      rw [hr]
      simp only
      have he : n.val = (seatAt g seat hi).board.length := by omega
      exact ⟨grave,survivors,by simpa [he] using hgrave,by simpa [he] using hsurv,rfl⟩
  · refine ⟨by simp, (seatAt g seat hi).graveyard, ?_, ?_, ?_⟩
    · exact (grave_same g seat hi).symm
    · simp [removed]
    · simp [retained]

/-- The outer step installs the checked survivor buffer after scanning one seat. -/
@[step] theorem seat_step (g : Game) (id : U8) (seat : Usize) (hi : seat.val < 2)
    (hb : (seatAt g seat hi).board.length ≤ 40)
    (hg : (seatAt g seat hi).graveyard.length ≤ 40)
    (hc : ∀ p ∈ (seatAt g seat hi).board.val, p.card.val < 52) :
    spells.Game.destroy_target_loop0.body id g seat ⦃ r =>
      ∃ (grave : alloc.vec.Vec cards.Card) (survivors : alloc.vec.Vec Permanent) (next : Usize),
        grave.val = (seatAt g seat hi).graveyard.val ++ removed id (seatAt g seat hi).board.val ∧
        survivors.val = retained id (seatAt g seat hi).board.val ∧
        next.val = seat.val + 1 ∧
        r = .cont ({g with seats := g.seats.set seat {seatAt g seat hi with graveyard := grave, board := survivors}}, next) ⦄ := by
  obtain ⟨result,hr,grave,survivors,hgrave,hsurv,hpacked⟩ := exact_result _ _ (scan g id seat hi hb hg hc)
  unfold spells.Game.destroy_target_loop0.body
  have hlt : seat < 2#usize := by scalar_tac
  simp only [hlt, ↓reduceIte, owner_refines, bind_ok]
  rw [hr,hpacked]
  simp only [packed,bind_ok]
  step
  step as ⟨s,back,hs,hback⟩
  have he : s = {seatAt g seat hi with graveyard := grave} := by
    simpa [withGrave,seatAt,Array.set_val_eq] using hs
  subst s
  simp only [hback]
  step as ⟨s,back,hs,hback⟩
  have he : s = {seatAt g seat hi with graveyard := grave} := by
    simpa [withGrave,seatAt,Array.set_val_eq] using hs
  subst s
  step as ⟨next,hnext⟩
  refine ⟨grave,survivors,next,hgrave,hsurv,hnext,?_⟩
  simp only [hback,withGrave]
  congr 3
  apply Aeneas.Std.Array.ext
  simp [Array.set_val_eq,List.set_set]

def update (g : Game) (seat : Usize) (hi : seat.val < 2)
    (grave : alloc.vec.Vec cards.Card) (board : alloc.vec.Vec Permanent) : Game :=
  {g with seats := g.seats.set seat {seatAt g seat hi with graveyard := grave, board := board}}

def SeatResult (before : Seat) (id : U8) (grave : alloc.vec.Vec cards.Card)
    (board : alloc.vec.Vec Permanent) : Prop :=
  grave.val = before.graveyard.val ++ removed id before.board.val ∧
  board.val = retained id before.board.val

/-- The actual outer loop processes both players in order and preserves every
    game field outside their battlefield/graveyard zones. -/
@[step] theorem destroy (g : Game) (id : U8)
    (hb : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 40)
    (hg : ∀ i : Fin 2, g.seats.val[i.val].graveyard.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52) :
    spells.Game.destroy_target g id ⦃ r =>
      ∃ (grave0 grave1 : alloc.vec.Vec cards.Card) (board0 board1 : alloc.vec.Vec Permanent),
        SeatResult g.seats.val[0] id grave0 board0 ∧
        SeatResult g.seats.val[1] id grave1 board1 ∧
        r = update (update g 0#usize (by decide) grave0 board0) 1#usize (by decide) grave1 board1 ⦄ := by
  unfold spells.Game.destroy_target spells.Game.destroy_target_loop0
  unfold loop
  apply WP.spec_bind (seat_step g id 0#usize (by decide) (hb 0) (hg 0) (hc 0))
  rintro result ⟨grave0,board0,next0,hg0,hb0,hn0,rfl⟩
  have nextZero : next0 = 1#usize := by scalar_tac
  subst next0
  simp only
  let first := update g 0#usize (by decide) grave0 board0
  have hseat : seatAt first 1#usize (by decide) = g.seats.val[1] := by
    simp [first,update,seatAt,Array.set_val_eq,List.getElem_set]
  unfold loop
  apply WP.spec_bind (seat_step first id 1#usize (by decide)
    (by rw [hseat]; exact hb 1) (by rw [hseat]; exact hg 1) (by rw [hseat]; exact hc 1))
  rintro result ⟨grave1,board1,next1,hg1,hb1,hn1,rfl⟩
  have nextOne : next1 = 2#usize := by scalar_tac
  subst next1
  simp only
  unfold loop
  simp only [spells.Game.destroy_target_loop0.body, lt_self_iff_false, ↓reduceIte, bind_ok, WP.spec_ok]
  refine ⟨grave0,grave1,board0,board1,?_,?_,rfl⟩
  · exact ⟨hg0,hb0⟩
  · simpa only [SeatResult,hseat] using And.intro hg1 hb1

def Destroyed (g : Game) (id : U8) (r : Game) : Prop :=
  ∃ (grave0 grave1 : alloc.vec.Vec cards.Card) (board0 board1 : alloc.vec.Vec Permanent),
    SeatResult g.seats.val[0] id grave0 board0 ∧
    SeatResult g.seats.val[1] id grave1 board1 ∧
    r = update (update g 0#usize (by decide) grave0 board0) 1#usize (by decide) grave1 board1

/-- The selected legal creature target reaches the shared destruction operation. -/
@[step] theorem instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (first second : Bool) (id : U8)
    (valid : (match slot with | .First => first | .Second => second) = true)
    (target : SpellCharacteristics.selectedTarget slot spell.targets = some (.Creature id))
    (hb : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 40)
    (hg : ∀ i : Fin 2, g.seats.val[i.val].graveyard.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52) :
    spells.Game.execute_instruction g spell (.Destroy slot) first second ⦃ r =>
      r.1 = false ∧ Destroyed g id r.2 ⦄ := by
  cases slot <;>
    simp only [spells.Game.execute_instruction,valid,bind_ok,↓reduceIte,
      SpellCharacteristics.target_slot_refines,target]
  all_goals
    step with destroy g id hb hg hc as ⟨after,grave0,grave1,board0,board1,h0,h1,he⟩
    exact ⟨grave0,grave1,board0,board1,h0,h1,he⟩

@[simp] theorem illegal_instruction (g : Game) (spell : StackSpell)
    (slot : spells.TargetSlot) (first second : Bool)
    (invalid : (match slot with | .First => first | .Second => second) = false) :
    spells.Game.execute_instruction g spell (.Destroy slot) first second = .ok (false,g) := by
  cases slot <;> simp [spells.Game.execute_instruction,invalid]

@[simp] theorem absent_instruction (g : Game) (spell : StackSpell)
    (slot : spells.TargetSlot) (first second : Bool)
    (target : SpellCharacteristics.selectedTarget slot spell.targets = none) :
    spells.Game.execute_instruction g spell (.Destroy slot) first second = .ok (false,g) := by
  cases slot <;> cases first <;> cases second <;>
    simp [spells.Game.execute_instruction,SpellCharacteristics.target_slot_refines,target]

def seatInventory (s : Seat) : List cards.Card :=
  s.hand.val ++ s.library.val ++ s.graveyard.val ++ (s.board.val.filter (fun p => p.token.isNone)).map Permanent.card

theorem seat_inventory (s : Seat) (id : U8) (grave : alloc.vec.Vec cards.Card)
    (board : alloc.vec.Vec Permanent) (h : SeatResult s id grave board) :
    (seatInventory {s with graveyard := grave, board := board}).Perm (seatInventory s) := by
  have hp := (partition id s.board.val).append_left
    (s.hand.val ++ s.library.val ++ s.graveyard.val)
  simpa only [seatInventory,h.1,h.2,List.append_assoc] using hp

/-- The selected object identity is absent in both resulting battlefields. -/
theorem no_target (g : Game) (id : U8) (r : Game) (h : Destroyed g id r) :
    ∀ i : Fin 2, ∀ p ∈ r.seats.val[i.val].board.val, p.id ≠ id := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  intro i p hp
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  rcases hi with hi | hi
  · simp [update,Array.set_val_eq,hi,List.getElem_set] at hp
    exact retained_excludes id _ p (by simpa only [h0.2] using hp)
  · simp [update,Array.set_val_eq,hi,List.getElem_set] at hp
    exact retained_excludes id _ p (by simpa only [h1.2] using hp)

theorem inventory_preserved (g : Game) (id : U8) (r : Game) (h : Destroyed g id r) :
    ∀ i : Fin 2, (seatInventory r.seats.val[i.val]).Perm (seatInventory g.seats.val[i.val]) := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  intro i
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  rcases hi with hi | hi
  · have h := seat_inventory g.seats.val[0] id grave0 board0 h0
    simpa [update,seatAt,Array.set_val_eq,hi,List.getElem_set] using h
  · have h := seat_inventory g.seats.val[1] id grave1 board1 h1
    simpa [update,seatAt,Array.set_val_eq,hi,List.getElem_set] using h

#print axioms inventory_preserved

#print axioms seat_inventory
#print axioms no_target

#print axioms instruction
#print axioms illegal_instruction
#print axioms absent_instruction

#print axioms destroy

#print axioms seat_step

#print axioms scan

#print axioms finished
#print axioms retained_excludes

#print axioms other_step

#print axioms partition
#print axioms matching_step
end SpellDestroy
