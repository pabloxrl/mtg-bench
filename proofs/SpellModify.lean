import SpellDestroy
import CombatMark

open Aeneas Aeneas.Std mtg_engine
namespace SpellModify

private theorem exact_result {α : Type} (m : Result α) (P : α → Prop)
    (h : m ⦃ r => P r ⦄) : ∃ value, m = .ok value ∧ P value := by
  cases m using Result.cases <;> simp_all

open SpellDestroy (seatAt)

def Applied (before after : spells.Temporary) (change : spells.Modification) : Prop :=
  after.power.val = before.power.val + change.power.val ∧
  after.toughness.val = before.toughness.val + change.toughness.val ∧
  after.grants = SpellCharacteristics.grants before.grants change.grant

/-- Updating an object changes only temporary characteristics. Immutable card
    identity, damage, tapped status and summoning sickness are retained. -/
@[step] theorem matching_step (g : Game) (change : spells.Modification) (id : U8)
    (seat n : Usize) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (hb : (seatAt g seat hi).board.length ≤ 40)
    (hit : ((seatAt g seat hi).board.val[n.val]'hn).id = id)
    (hp : -32768 ≤ ((seatAt g seat hi).board.val[n.val]'hn).temporary.power.val + change.power.val ∧
      ((seatAt g seat hi).board.val[n.val]'hn).temporary.power.val + change.power.val ≤ 32767)
    (ht : -32768 ≤ ((seatAt g seat hi).board.val[n.val]'hn).temporary.toughness.val + change.toughness.val ∧
      ((seatAt g seat hi).board.val[n.val]'hn).temporary.toughness.val + change.toughness.val ≤ 32767) :
    spells.Game.execute_instruction_loop3_loop0.body change id seat g n ⦃ r =>
      ∃ (temporary : spells.Temporary) (next : Usize),
        Applied ((seatAt g seat hi).board.val[n.val]'hn).temporary temporary change ∧
        next.val = n.val + 1 ∧
        r = .cont ({g with seats := g.seats.set seat {seatAt g seat hi with board := (seatAt g seat hi).board.set n {((seatAt g seat hi).board.val[n.val]'hn) with temporary}}}, next) ⦄ := by
  unfold spells.Game.execute_instruction_loop3_loop0.body
  step as ⟨s,hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  subst s
  have hlt : n < alloc.vec.Vec.len (seatAt g seat hi).board := by scalar_tac
  simp only [seatAt] at hlt
  simp only [hlt, ↓reduceIte]
  step as ⟨p,hpindex⟩
  have hep : p = (seatAt g seat hi).board.val[n.val]'hn := by simpa [seatAt] using hpindex
  simp only [seatAt] at hep hit hp ht
  simp only [hep,hit,↓reduceIte]
  step as ⟨p1,hp1⟩
  have he1 : p1 = p := by simpa only [hpindex] using hp1
  subst p1
  have checked := SpellCharacteristics.modification_refines p.temporary change
    (by simpa only [hep] using hp) (by simpa only [hep] using ht)
  rw [hep] at checked
  step with checked as ⟨temporary,hpower,htough,hgrant⟩
  step as ⟨s,back,hs,hback⟩
  step as ⟨p2,back2,hp2,hback2⟩
  step as ⟨next,hnext⟩
  refine ⟨temporary,next,?_,hnext,?_⟩
  · simpa only [Applied,seatAt,hep] using And.intro hpower (And.intro htough hgrant)
  · simp only [hback,hback2,hs,hp2,seatAt]

@[step] theorem other_step (g : Game) (change : spells.Modification) (id : U8)
    (seat n : Usize) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (hb : (seatAt g seat hi).board.length ≤ 40)
    (miss : ((seatAt g seat hi).board.val[n.val]'hn).id ≠ id) :
    spells.Game.execute_instruction_loop3_loop0.body change id seat g n ⦃ r =>
      ∃ next : Usize, next.val = n.val + 1 ∧ r = .cont (g,next) ⦄ := by
  unfold spells.Game.execute_instruction_loop3_loop0.body
  step as ⟨s,hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  subst s
  have hlt : n < alloc.vec.Vec.len (seatAt g seat hi).board := by scalar_tac
  simp only [seatAt] at hlt
  simp only [hlt,↓reduceIte]
  step as ⟨p,hp⟩
  have hep : p = (seatAt g seat hi).board.val[n.val]'hn := by simpa [seatAt] using hp
  simp only [seatAt] at hep miss
  simp only [hep,miss,↓reduceIte]
  step as ⟨next,hnext⟩
  exact ⟨next,hnext,rfl⟩

def packed (g : Game) :=
  (g.seats,g.active,g.actor,g.turn,g.phase,g.rng,g.next_id,g.land_played,
    g.priority_point,g.mana,g.stack,g.triggers,g.priority,g.combat,g.first_damage_step,
    g.early_participants,g.kept,g.declarations,g.mulligans,g.bottom,g.outcome)

@[step] theorem finished (g : Game) (change : spells.Modification) (id : U8)
    (seat n : Usize) (hi : seat.val < 2)
    (hn : (seatAt g seat hi).board.length ≤ n.val) :
    spells.Game.execute_instruction_loop3_loop0.body change id seat g n ⦃ r =>
      r = .done (packed g) ⦄ := by
  unfold spells.Game.execute_instruction_loop3_loop0.body
  step as ⟨s,hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  have hnot : ¬n < alloc.vec.Vec.len s.board := by rw [he]; scalar_tac
  simp only [hnot,↓reduceIte,WP.spec_ok]
  rfl

/-- This relation describes the selected layer-6 grants and layer-7c additions
    while preserving immutable identity and all unrelated object state. -/
def Modified (before after : Permanent) (change : spells.Modification) : Prop :=
  Applied before.temporary after.temporary change ∧ after = {before with temporary := after.temporary}

theorem modified_card {before after : Permanent} {change : spells.Modification}
    (h : Modified before after change) : after.card = before.card := by
  rw [h.2]

theorem modified_id {before after : Permanent} {change : spells.Modification}
    (h : Modified before after change) : after.id = before.id := by
  rw [h.2]

theorem modified_damage {before after : Permanent} {change : spells.Modification}
    (h : Modified before after change) : after.damage = before.damage := by
  rw [h.2]

/-- Updating temporary state cannot add or remove a physical card. -/
theorem board_inventory (board : alloc.vec.Vec Permanent) (n : Usize)
    (hn : n.val < board.length) (temporary : spells.Temporary) :
    ((board.set n {board.val[n.val]'hn with temporary}).val.map Permanent.card) =
      board.val.map Permanent.card := by
  simp only [alloc.vec.Vec.set_val_eq,List.map_set]
  have he : (board.val.map Permanent.card)[n.val]'(by simpa using hn) =
      (board.val[n.val]'hn).card := by simp
  rw [← he]
  exact List.set_getElem_self _

/-- Two permitted additions/grants commute at the representation level.
    Arithmetic safety for each execution is supplied by the refinement premise. -/
theorem applied_commute (initial left right finalLeft finalRight : spells.Temporary)
    (a b : spells.Modification)
    (ha : Applied initial left a) (hab : Applied left finalLeft b)
    (hb : Applied initial right b) (hba : Applied right finalRight a) :
    finalLeft = finalRight := by
  have hp : finalLeft.power = finalRight.power := by
    apply IScalar.eq_of_val_eq
    rcases ha with ⟨ha,_,_⟩
    rcases hab with ⟨hab,_,_⟩
    rcases hb with ⟨hb,_,_⟩
    rcases hba with ⟨hba,_,_⟩
    omega
  have ht : finalLeft.toughness = finalRight.toughness := by
    apply IScalar.eq_of_val_eq
    have ha := ha.2.1
    have hab := hab.2.1
    have hb := hb.2.1
    have hba := hba.2.1
    omega
  have hk : finalLeft.grants = finalRight.grants := by
    rw [hab.2.2,hba.2.2,ha.2.2,hb.2.2]
    rw [SpellCharacteristics.grants_associate,SpellCharacteristics.grants_associate,
      SpellCharacteristics.grants_commute a.grant b.grant]
  cases finalLeft
  cases finalRight
  simp_all

/-- Mathematical effective change, expressed in unbounded integers. -/
def changed (change : spells.Modification) (p : Permanent) : TwoDeck.Permanent :=
  {TwoDeck.permanent p with
    temporaryPower := p.temporary.power.val + change.power.val
    temporaryToughness := p.temporary.toughness.val + change.toughness.val
    temporaryGrants := SpellCharacteristics.grants p.temporary.grants change.grant}

def changePrefix (change : spells.Modification) (id : U8) (ps : List Permanent) (n : Nat) :
    List TwoDeck.Permanent :=
  ps.mapIdx (fun i p => if i < n ∧ p.id = id then changed change p else TwoDeck.permanent p)

@[simp] theorem prefix_length (change : spells.Modification) (id : U8) (ps : List Permanent) (n : Nat) :
    (changePrefix change id ps n).length = ps.length := by simp [changePrefix]

theorem prefix_get (change : spells.Modification) (id : U8) (ps : List Permanent) (n i : Nat)
    (hi : i < ps.length) :
    (changePrefix change id ps n)[i]'(by simpa using hi) =
      if i < n ∧ ps[i].id = id then changed change ps[i] else TwoDeck.permanent ps[i] := by
  simp [changePrefix]

theorem changed_refines (p : Permanent) (change : spells.Modification) (temporary : spells.Temporary)
    (h : Applied p.temporary temporary change) :
    TwoDeck.permanent {p with temporary} = changed change p := by
  simp only [TwoDeck.permanent,changed,h.1,h.2.1,h.2.2]

theorem prefix_succ (change : spells.Modification) (id : U8) (ps : List Permanent) (n : Nat)
    (hn : n < ps.length) :
    changePrefix change id ps (n+1) = (changePrefix change id ps n).set n
      (if ps[n].id = id then changed change ps[n] else TwoDeck.permanent ps[n]) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < ps.length := by simpa using hj1
    rw [prefix_get change id ps (n+1) j hj,List.getElem_set]
    by_cases he : n = j
    · subst j; simp [hn]
    · simp only [he,↓reduceIte,prefix_get change id ps n j hj]
      have hn' : j < n+1 ↔ j < n := by omega
      simp only [hn']

theorem prefix_start (change : spells.Modification) (id : U8) (ps : List Permanent) :
    changePrefix change id ps 0 = ps.map TwoDeck.permanent := by
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp [changePrefix]

theorem prefix_end (change : spells.Modification) (id : U8) (ps : List Permanent) :
    changePrefix change id ps ps.length = ps.map
      (fun p => if p.id = id then changed change p else TwoDeck.permanent p) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hn : i < ps.length := by simpa using hi
    simp [prefix_get change id ps ps.length i hn,hn]

/-- The scan's next object is still exactly the original object. This lets
    arithmetic bounds be taken from initialized inputs instead of assuming
    them anew after every mutation. -/
theorem prefix_next (change : spells.Modification) (id : U8) (ps : List Permanent)
    (board : alloc.vec.Vec Permanent) (n : Nat)
    (he : board.val.map TwoDeck.permanent = changePrefix change id ps n)
    (hn : n < ps.length) :
    ∃ hidx : n < board.val.length, board.val[n] = ps[n] := by
  have hlen : board.val.length = ps.length := by
    have h := congrArg List.length he
    simpa using h
  have hidx : n < board.val.length := by omega
  refine ⟨hidx,?_⟩
  apply CombatMark.permanent_injective
  have hget := congrArg (fun xs => xs[n]?) he
  simpa [List.getElem?_eq_getElem, hidx, hn, changePrefix] using hget

def withBoard (g : Game) (seat : Usize) (hi : seat.val < 2) (board : alloc.vec.Vec Permanent) : Game :=
  {g with seats := g.seats.set seat {seatAt g seat hi with board}}

@[simp] theorem seat_board (g : Game) (seat : Usize) (hi : seat.val < 2) (board : alloc.vec.Vec Permanent) :
    seatAt (withBoard g seat hi board) seat hi = {seatAt g seat hi with board} := by
  simp [withBoard,seatAt,Array.set_val_eq]

theorem board_twice (g : Game) (seat : Usize) (hi : seat.val < 2) (a b : alloc.vec.Vec Permanent) :
    withBoard (withBoard g seat hi a) seat hi b = withBoard g seat hi b := by
  simp only [withBoard,seatAt,Array.set_val_eq,List.getElem_set_self]
  congr 1
  apply Aeneas.Std.Array.ext
  simp [Array.set_val_eq,List.set_set]

theorem board_same (g : Game) (seat : Usize) (hi : seat.val < 2) :
    withBoard g seat hi (seatAt g seat hi).board = g := by
  have he : g.seats.set seat (seatAt g seat hi) = g.seats := by
    apply Aeneas.Std.Array.ext
    simp [seatAt,Array.set_val_eq,List.set_getElem_self]
  change {g with seats := g.seats.set seat (seatAt g seat hi)} = g
  rw [he]

def Safe (change : spells.Modification) (p : Permanent) : Prop :=
  (-32768 ≤ p.temporary.power.val + change.power.val ∧ p.temporary.power.val + change.power.val ≤ 32767) ∧
  (-32768 ≤ p.temporary.toughness.val + change.toughness.val ∧ p.temporary.toughness.val + change.toughness.val ≤ 32767)

/-- The arithmetic premises concern the initial board; the untouched suffix
    invariant establishes them at each actual runtime mutation. -/
@[step] theorem scan (g : Game) (change : spells.Modification) (id : U8)
    (seat : Usize) (hi : seat.val < 2) (hb : (seatAt g seat hi).board.length ≤ 40)
    (hs : ∀ p ∈ (seatAt g seat hi).board.val, p.id = id → Safe change p) :
    spells.Game.execute_instruction_loop3_loop0 g change id seat 0#usize ⦃ r =>
      ∃ board : alloc.vec.Vec Permanent,
        board.val.map TwoDeck.permanent = (seatAt g seat hi).board.val.map
          (fun p => if p.id = id then changed change p else TwoDeck.permanent p) ∧
        r = packed (withBoard g seat hi board) ⦄ := by
  unfold spells.Game.execute_instruction_loop3_loop0
  apply loop.spec_decr_nat
    (fun x => (seatAt g seat hi).board.length - x.2.val)
    (fun x => x.2.val ≤ (seatAt g seat hi).board.length ∧ ∃ board : alloc.vec.Vec Permanent,
      x.1 = withBoard g seat hi board ∧ board.val.map TwoDeck.permanent =
        changePrefix change id (seatAt g seat hi).board.val x.2.val)
  · rintro ⟨current,n⟩ ⟨hn,board,hcurrent,hprefix⟩
    dsimp only at hn hcurrent hprefix ⊢
    subst current
    have hlen : board.length = (seatAt g seat hi).board.length := by
      have he := congrArg List.length hprefix
      simpa using he
    by_cases hlt : n.val < (seatAt g seat hi).board.length
    · obtain ⟨hidx,hobject⟩ := prefix_next change id _ board n.val hprefix hlt
      by_cases hit : ((seatAt g seat hi).board.val[n.val]'hlt).id = id
      · have safe := hs _ (List.getElem_mem hlt) hit
        apply WP.spec_mono (matching_step (withBoard g seat hi board) change id seat n hi
          (by simpa using hidx) (by simp only [seat_board]; omega)
          (by simpa only [seat_board,hobject] using hit)
          (by simpa only [seat_board,hobject] using safe.1)
          (by simpa only [seat_board,hobject] using safe.2))
        rintro result ⟨temporary,next,happlied,hnext,rfl⟩
        simp only
        let updated := board.set n {board.val[n.val]'hidx with temporary}
        refine ⟨⟨by omega,updated,?_,?_⟩,by omega⟩
        · simpa only [updated,withBoard,seatAt,Array.set_val_eq,List.getElem_set_self] using board_twice g seat hi board updated
        · simp only [updated,alloc.vec.Vec.set_val_eq,List.map_set]
          rw [hnext,prefix_succ change id _ n.val hlt,if_pos hit]
          rw [hprefix]
          congr 1
          rw [hobject]
          apply changed_refines
          simpa only [seat_board,hobject] using happlied
      · apply WP.spec_mono (other_step (withBoard g seat hi board) change id seat n hi
          (by simpa using hidx) (by simp only [seat_board]; omega)
          (by simpa only [seat_board,hobject] using hit))
        rintro result ⟨next,hnext,rfl⟩
        simp only
        refine ⟨⟨by omega,board,rfl,?_⟩,by omega⟩
        rw [hnext,prefix_succ change id _ n.val hlt,if_neg hit,← hprefix]
        have he : (board.val.map TwoDeck.permanent)[n.val]'(by simpa using hidx) =
            TwoDeck.permanent ((seatAt g seat hi).board.val[n.val]'hlt) := by simp [hobject]
        rw [← he,List.set_getElem_self]
    · apply WP.spec_mono (finished (withBoard g seat hi board) change id seat n hi (by simp only [seat_board]; omega))
      intro result hr
      rw [hr]
      simp only
      refine ⟨board,?_,rfl⟩
      have he : n.val = (seatAt g seat hi).board.length := by omega
      simpa only [he,prefix_end] using hprefix
  · refine ⟨by simp,(seatAt g seat hi).board,(board_same g seat hi).symm,?_⟩
    exact (prefix_start change id (seatAt g seat hi).board.val).symm

@[step] theorem seat_step (g : Game) (change : spells.Modification) (id : U8)
    (seat : Usize) (hi : seat.val < 2) (hb : (seatAt g seat hi).board.length ≤ 40)
    (hs : ∀ p ∈ (seatAt g seat hi).board.val, p.id = id → Safe change p) :
    spells.Game.execute_instruction_loop3.body change id g seat ⦃ r =>
      ∃ (board : alloc.vec.Vec Permanent) (next : Usize),
        board.val.map TwoDeck.permanent = (seatAt g seat hi).board.val.map
          (fun p => if p.id = id then changed change p else TwoDeck.permanent p) ∧
        next.val = seat.val + 1 ∧ r = .cont (withBoard g seat hi board,next) ⦄ := by
  obtain ⟨result,hr,board,hboard,hpacked⟩ := exact_result _ _ (scan g change id seat hi hb hs)
  unfold spells.Game.execute_instruction_loop3.body
  have hlt : seat < 2#usize := by scalar_tac
  simp only [hlt,↓reduceIte]
  rw [hr,hpacked]
  simp only [packed,bind_ok]
  step as ⟨next,hnext⟩
  exact ⟨board,next,hboard,hnext,rfl⟩

def BoardResult (before after : alloc.vec.Vec Permanent) (change : spells.Modification) (id : U8) : Prop :=
  after.val.map TwoDeck.permanent = before.val.map
    (fun p => if p.id = id then changed change p else TwoDeck.permanent p)

@[step] theorem both_seats (g : Game) (change : spells.Modification) (id : U8)
    (hb : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 40)
    (hs : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id = id → Safe change p) :
    spells.Game.execute_instruction_loop3 g change id 0#usize ⦃ r =>
      ∃ (board0 board1 : alloc.vec.Vec Permanent),
        BoardResult g.seats.val[0].board board0 change id ∧
        BoardResult g.seats.val[1].board board1 change id ∧
        r = withBoard (withBoard g 0#usize (by decide) board0) 1#usize (by decide) board1 ⦄ := by
  unfold spells.Game.execute_instruction_loop3
  unfold loop
  apply WP.spec_bind (seat_step g change id 0#usize (by decide) (hb 0) (hs 0))
  rintro result ⟨board0,next0,hb0,hn0,rfl⟩
  have nextZero : next0 = 1#usize := by scalar_tac
  subst next0
  simp only
  let first := withBoard g 0#usize (by decide) board0
  have hseat : seatAt first 1#usize (by decide) = g.seats.val[1] := by
    simp [first,withBoard,seatAt,Array.set_val_eq,List.getElem_set]
  unfold loop
  apply WP.spec_bind (seat_step first change id 1#usize (by decide)
    (by rw [hseat]; exact hb 1) (by rw [hseat]; exact hs 1))
  rintro result ⟨board1,next1,hb1,hn1,rfl⟩
  have nextOne : next1 = 2#usize := by scalar_tac
  subst next1
  simp only
  unfold loop
  simp only [spells.Game.execute_instruction_loop3.body,lt_self_iff_false,↓reduceIte,bind_ok,WP.spec_ok]
  refine ⟨board0,board1,hb0,?_,rfl⟩
  simpa only [BoardResult,hseat] using hb1

def ModifiedGame (g r : Game) (change : spells.Modification) (id : U8) : Prop :=
  ∃ (board0 board1 : alloc.vec.Vec Permanent),
    BoardResult g.seats.val[0].board board0 change id ∧
    BoardResult g.seats.val[1].board board1 change id ∧
    r = withBoard (withBoard g 0#usize (by decide) board0) 1#usize (by decide) board1

@[step] theorem instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (change : spells.Modification) (first second : Bool) (id : U8)
    (valid : (match slot with | .First => first | .Second => second) = true)
    (target : SpellCharacteristics.selectedTarget slot spell.targets = some (.Creature id))
    (hb : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 40)
    (hs : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id = id → Safe change p) :
    spells.Game.execute_instruction g spell (.Modify slot change) first second ⦃ r =>
      r.1 = false ∧ ModifiedGame g r.2 change id ⦄ := by
  cases slot <;>
    simp only [spells.Game.execute_instruction,valid,bind_ok,↓reduceIte,
      SpellCharacteristics.target_slot_refines,target]
  all_goals
    step with both_seats g change id hb hs as ⟨after,board0,board1,h0,h1,he⟩
    exact ⟨board0,board1,h0,h1,he⟩

@[simp] theorem illegal_instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (change : spells.Modification) (first second : Bool)
    (invalid : (match slot with | .First => first | .Second => second) = false) :
    spells.Game.execute_instruction g spell (.Modify slot change) first second = .ok (false,g) := by
  cases slot <;> simp [spells.Game.execute_instruction,invalid]

/-- The complete characteristic transformation preserves physical cards, not
    merely the per-object update helper. -/
theorem result_cards (before after : alloc.vec.Vec Permanent) (change : spells.Modification) (id : U8)
    (h : BoardResult before after change id) :
    after.val.map Permanent.card = before.val.map Permanent.card := by
  have cards := congrArg (List.map TwoDeck.Permanent.card) h
  simp only [BoardResult,List.map_map] at cards
  have projected : (after.val.map Permanent.card).map UScalar.val =
      (before.val.map Permanent.card).map UScalar.val := by
    simpa [List.map_map,Function.comp_def,changed,TwoDeck.permanent,apply_ite] using cards
  exact (List.map_inj_right (fun a b he => UScalar.eq_of_val_eq he)).mp projected

theorem result_physical_cards (before after : alloc.vec.Vec Permanent)
    (change : spells.Modification) (id : U8) (h : BoardResult before after change id) :
    (after.val.filter (fun p => p.token.isNone)).map Permanent.card =
      (before.val.filter (fun p => p.token.isNone)).map Permanent.card := by
  have cards := congrArg (fun ps : List TwoDeck.Permanent =>
    (ps.filter (fun p => p.token.isNone)).map TwoDeck.Permanent.card) h
  have projected :
      ((after.val.filter (fun p => p.token.isNone)).map Permanent.card).map UScalar.val =
      ((before.val.filter (fun p => p.token.isNone)).map Permanent.card).map UScalar.val := by
    simpa [List.filter_map, List.map_map, Function.comp_def, changed, TwoDeck.permanent, apply_ite] using cards
  exact (List.map_inj_right (fun a b he => UScalar.eq_of_val_eq he)).mp projected

theorem inventory_preserved (g r : Game) (change : spells.Modification) (id : U8)
    (h : ModifiedGame g r change id) :
    ∀ i : Fin 2, SpellDestroy.seatInventory r.seats.val[i.val] =
      SpellDestroy.seatInventory g.seats.val[i.val] := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  intro i
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  have hc0 := result_physical_cards _ _ _ _ h0
  have hc1 := result_physical_cards _ _ _ _ h1
  rcases hi with hi | hi <;>
    simp [SpellDestroy.seatInventory,withBoard,seatAt,Array.set_val_eq,hi,List.getElem_set,hc0,hc1]

@[simp] theorem absent_instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (change : spells.Modification) (first second : Bool)
    (selected : SpellCharacteristics.selectedTarget slot spell.targets = none) :
    spells.Game.execute_instruction g spell (.Modify slot change) first second = .ok (false,g) := by
  cases slot <;> cases first <;> cases second <;>
    simp [spells.Game.execute_instruction,SpellCharacteristics.target_slot_refines,selected]

#print axioms result_cards
#print axioms inventory_preserved
#print axioms absent_instruction

#print axioms instruction
#print axioms illegal_instruction

#print axioms both_seats

#print axioms seat_step

#print axioms scan

#print axioms changed_refines
#print axioms prefix_next

#print axioms board_inventory
#print axioms applied_commute

#print axioms matching_step
#print axioms other_step
#print axioms finished
end SpellModify
