import SpellInstruction
import SpellProgram
import InteractionInventory

open Aeneas Aeneas.Std mtg_engine
namespace SpellConservation
open SpellDestroy

/-- Instructions cannot mutate turn, priority, stack or any other non-seat field. -/
def Frame (g after : Game) : Prop := after = {g with seats := after.seats}

def Conserved (g after : Game) : Prop :=
  Frame g after ∧ ∀ i : Fin 2,
    (seatInventory after.seats.val[i.val]).Perm (seatInventory g.seats.val[i.val])

theorem unchanged (g : Game) : Conserved g g := by
  exact ⟨by cases g; rfl, fun _ => List.Perm.refl _⟩

theorem damage_seat (before after : Seat) (id : U8) (amount : U16)
    (h : InteractionCreatureTargets.SeatEffect before after id amount) :
    seatInventory after = seatInventory before := by
  have cards := congrArg (List.map TwoDeck.Permanent.card) h.2.2.2.2
  have projected : (after.board.val.map Permanent.card).map UScalar.val =
      (before.board.val.map Permanent.card).map UScalar.val := by
    simpa [List.map_map,Function.comp_def,InteractionCreatureDamage.marked,TwoDeck.permanent,apply_ite] using cards
  have equal := (List.map_inj_right (fun a b he => UScalar.eq_of_val_eq he)).mp projected
  simp [seatInventory,h.2.1,h.2.2.1,h.2.2.2.1,equal]

theorem damage (g after : Game) (target : Target) (amount : U16)
    (h : SpellDamage.Effect g target amount after) : Conserved g after := by
  cases target with
  | Player player =>
    obtain ⟨life,hl,rfl⟩ := h
    refine ⟨rfl,?_⟩
    intro i
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    cases player <;> rcases hi with hi | hi <;>
      simp [seatInventory,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hi]
  | Creature id =>
    simp only [SpellDamage.Effect] at h
    split_ifs at h with legal
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := h
      refine ⟨rfl,?_⟩
      intro i
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      have e0 := damage_seat _ _ _ _ h0
      have e1 := damage_seat _ _ _ _ h1
      rcases hi with hi | hi <;>
        simp [Array.set_val_eq,hi,e0,e1]
    · subst after
      exact unchanged g

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (h : ∃ s : Seat,
      SpellDraw.DrawState (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)) s failed amount.val ∧
      after = {g with seats := g.seats.set (OpeningTransition.actorIndex spell.controller) s}) :
    Conserved g after := by
  obtain ⟨s,hd,rfl⟩ := h
  have hp := hd.2.2.2.2.2.2.1
  have seat : (seatInventory s).Perm
      (seatInventory (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller))) := by
    unfold SpellDraw.inventory at hp
    have extra := hp.append_right
      ((TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.val ++
        (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val.map Permanent.card)
    simpa only [seatInventory,hd.2.2.2.2.1,hd.2.2.2.2.2.1,List.append_assoc] using extra
  refine ⟨rfl,?_⟩
  intro i
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  cases hc : spell.controller <;> rcases hi with hi | hi <;>
    simpa [OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc,hi] using
      (show (seatInventory s).Perm (seatInventory (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller))) from seat)

theorem destroy (g after : Game) (id : U8) (h : Destroyed g id after) : Conserved g after := by
  refine ⟨?_, inventory_preserved g id after h⟩
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  rfl

theorem modify (g after : Game) (change : spells.Modification) (id : U8)
    (h : SpellModify.ModifiedGame g after change id) : Conserved g after := by
  refine ⟨?_,fun i => (SpellModify.inventory_preserved g after change id h i) ▸ List.Perm.refl _⟩
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  rfl

/-- Every checked instruction conserves each controller's physical cards,
    including failed draws and destruction. -/
theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (h : SpellInstruction.Effect g spell instruction first second failed after) :
    Conserved g after := by
  cases instruction with
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SpellInstruction.Effect] at h
      cases ht : SpellInstruction.selected spell slot first second with
      | none => simp only [ht] at h; rw [h.2]; exact unchanged g
      | some target => exact damage g after target amount (by simpa only [ht] using h.2)
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact draw g after spell amount failed h
  | Destroy slot =>
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell slot first second with
    | none => simp only [ht] at h; rw [h.2]; exact unchanged g
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; exact unchanged g
      | Creature id => exact destroy g after id (by simpa only [ht] using h.2)
  | Modify slot change =>
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell slot first second with
    | none => simp only [ht] at h; rw [h.2]; exact unchanged g
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; exact unchanged g
      | Creature id => exact modify g after change id (by simpa only [ht] using h.2)

theorem trans (g middle after : Game) (first : Conserved g middle) (second : Conserved middle after) :
    Conserved g after := by
  refine ⟨?_,fun i => (second.2 i).trans (first.2 i)⟩
  unfold Frame at *
  rw [second.1,first.1]

theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : SpellProgram.Sequenced g after spell program first second failed) :
    Conserved g after := by
  obtain ⟨middle,failedHead,head,tail⟩ := h
  have one := instruction g middle spell program.first first second failedHead head
  cases ht : program.second with
  | none =>
    simp only [ht] at tail
    rw [tail.1]
    exact one
  | some instr =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,he⟩ := tail
    exact trans g middle after one (instruction middle after spell instr first second failedNext next)

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : SpellProgram.Executed g after spell program first second failed) :
    Conserved g after := by
  unfold SpellProgram.Executed at h
  split_ifs at h
  · exact sequenced g after spell program first second failed h
  · rw [h.1]
    exact unchanged g

/-- Physical-card conservation derives all zone capacities after effects. -/
theorem zone_total (g after : Game) (h : Conserved g after) (i : Fin 2) :
    after.seats.val[i.val].hand.length + after.seats.val[i.val].library.length +
      after.seats.val[i.val].graveyard.length + after.seats.val[i.val].board.length =
    g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
      g.seats.val[i.val].graveyard.length + g.seats.val[i.val].board.length := by
  have count := (h.2 i).length_eq
  simpa [seatInventory,List.length_append,List.length_map,Nat.add_assoc] using count

theorem zone_bounds (g after : Game) (h : Conserved g after) (i : Fin 2)
    (bound : g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
      g.seats.val[i.val].graveyard.length + g.seats.val[i.val].board.length ≤ 40) :
    after.seats.val[i.val].hand.length + after.seats.val[i.val].library.length ≤ 40 ∧
      after.seats.val[i.val].graveyard.length ≤ 40 ∧ after.seats.val[i.val].board.length ≤ 40 := by
  have total := zone_total g after h i
  omega

theorem grave_room (g after : Game) (h : Conserved g after) (i : Fin 2)
    (reserved : g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
      g.seats.val[i.val].graveyard.length + g.seats.val[i.val].board.length < 40) :
    after.seats.val[i.val].graveyard.length < 40 := by
  have total := zone_total g after h i
  omega

#print axioms zone_bounds
#print axioms grave_room
#print axioms executed
#print axioms instruction
end SpellConservation
