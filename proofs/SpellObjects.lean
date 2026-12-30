import SpellAllocation

open Aeneas Aeneas.Std mtg_engine
namespace SpellObjects

def key (p : Permanent) : Nat × Nat := (p.id.val,p.card.val)
def keys (g : Game) := g.seats.val[0].board.val.map key ++ g.seats.val[1].board.val.map key

def Retained (g after : Game) : Prop :=
  ∀ i : Fin 2, (after.seats.val[i.val].board.val.map key).Sublist (g.seats.val[i.val].board.val.map key)

theorem damage_seat (s r : Seat) (id : U8) (amount : U16)
    (h : InteractionCreatureTargets.SeatEffect s r id amount) : r.board.val.map key = s.board.val.map key := by
  unfold key
  have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => (p.id,p.card))) h.2.2.2.2
  simpa [List.map_map,Function.comp_def,InteractionCreatureDamage.marked,TwoDeck.permanent,key,apply_ite] using mapped

theorem damage (g after : Game) (target : Target) (amount : U16)
    (h : SpellDamage.Effect g target amount after) : Retained g after := by
  cases target with
  | Player player =>
    obtain ⟨life,hl,rfl⟩ := h
    intro i
    fin_cases i <;> cases player <;> simp [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
  | Creature id =>
    simp only [SpellDamage.Effect] at h
    split_ifs at h with legal
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := h
      have e0 := damage_seat _ _ _ _ h0
      have e1 := damage_seat _ _ _ _ h1
      intro i
      fin_cases i <;> simp [Array.set_val_eq,e0,e1]
    · subst after; intro i; rfl

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (h : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed after) :
    Retained g after := by
  obtain ⟨s,hd,rfl⟩ := h
  intro i
  fin_cases i <;> cases hc : spell.controller <;>
    simp [hd.2.2.2.2.2.1,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc]

theorem destroy (g after : Game) (id : U8) (h : SpellDestroy.Destroyed g id after) : Retained g after := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  have sub0 := (List.filter_sublist (p := fun p : Permanent => !(p.id == id)) (l := g.seats.val[0].board.val)).map key
  have sub1 := (List.filter_sublist (p := fun p : Permanent => !(p.id == id)) (l := g.seats.val[1].board.val)).map key
  intro i
  fin_cases i
  · simpa [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.2,SpellDestroy.retained] using sub0
  · simpa [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h1.2,SpellDestroy.retained] using sub1

theorem modified_board (before after : alloc.vec.Vec Permanent) (change : spells.Modification) (id : U8)
    (h : SpellModify.BoardResult before after change id) : after.val.map key = before.val.map key := by
  unfold key
  have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => (p.id,p.card))) h
  simpa [SpellModify.BoardResult,List.map_map,Function.comp_def,SpellModify.changed,TwoDeck.permanent,key,apply_ite] using mapped

theorem modify (g after : Game) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g after change id) : Retained g after := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  have e0 := modified_board _ _ _ _ h0
  have e1 := modified_board _ _ _ _ h1
  intro i
  fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,e0,e1]

theorem counter_board (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8)
    (h : CounterScan.BoardResult before after amount id) : after.val.map key = before.val.map key := by
  unfold key
  have mapped := congrArg (List.map (fun p : Permanent × Nat => key p.1)) h
  simpa [List.map_map,Function.comp_def,CounterScan.view,CounterScan.changed,key,apply_ite] using mapped

theorem counters (g after : Game) (id : U8) (amount : U16)
    (h : CounterInstruction.ModifiedGame g after amount id) : Retained g after := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  have e0 := counter_board _ _ _ _ h0
  have e1 := counter_board _ _ _ _ h1
  intro i
  fin_cases i <;> simp [CounterScan.withBoard,CounterEffect.seatAt,Array.set_val_eq,e0,e1]

theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (domain : SpellNoAllocation.Instruction instruction)
    (h : SpellInstruction.Effect g spell instruction first second failed after) : Retained g after := by
  cases instruction with
  | CreateTokens _ _ _ => contradiction
  | AddCounters slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SpellInstruction.Effect] at h
      cases target : SpellInstruction.selected spell slot first second with
      | none => simp only [target] at h; rw [h.2]; intro i; rfl
      | some chosen =>
        cases chosen with
        | Player player => simp only [target] at h; rw [h.2]; intro i; rfl
        | Creature id => exact counters g after id amount (by simpa only [target] using h.2)
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SpellInstruction.Effect] at h
      cases ht : SpellInstruction.selected spell slot first second with
      | none => simp only [ht] at h; rw [h.2]; intro i; rfl
      | some target => exact damage g after target amount (by simpa only [ht] using h.2)
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact draw g after spell amount failed h
  | Destroy slot =>
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell slot first second with
    | none => simp only [ht] at h; rw [h.2]; intro i; rfl
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; intro i; rfl
      | Creature id => exact destroy g after id (by simpa only [ht] using h.2)
  | Modify slot change =>
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell slot first second with
    | none => simp only [ht] at h; rw [h.2]; intro i; rfl
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; intro i; rfl
      | Creature id => exact modify g after id change (by simpa only [ht] using h.2)

theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (domain : SpellNoAllocation.Program program) (h : SpellProgram.Sequenced g after spell program first second failed) :
    Retained g after := by
  obtain ⟨middle,failedHead,head,tail⟩ := h
  have one := instruction g middle spell program.first first second failedHead domain.1 head
  cases ht : program.second with
  | none => simp only [ht] at tail; rw [tail.1]; exact one
  | some instr =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,he⟩ := tail
    have two := instruction middle after spell instr first second failedNext (domain.2 instr ht) next
    exact fun i => (two i).trans (one i)

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (domain : SpellNoAllocation.Program program) (h : SpellProgram.Executed g after spell program first second failed) :
    Retained g after := by
  unfold SpellProgram.Executed at h
  split_ifs at h
  · exact sequenced g after spell program first second failed domain h
  · rw [h.1]; intro i; rfl

theorem post (g pruned : Game) (spell : StackSpell) (h : SpellPost.Post g spell pruned) :
    Retained g pruned := by
  obtain ⟨grave,s0,s1,hgrave,h0,h1,hframe,hcombat⟩ := h
  have sub0 := (SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    (SpellPost.seated g spell grave).val[0].board.val).map key
  have sub1 := (SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    (SpellPost.seated g spell grave).val[1].board.val).map key
  rw [← h0.2.2.2.2] at sub0
  rw [← h1.2.2.2.2] at sub1
  rw [hframe]
  intro i
  fin_cases i <;> cases hc : spell.controller
  all_goals
    simp [SpellPost.cleared,SpellPost.seated,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc] at sub0 sub1 ⊢
  all_goals assumption

theorem finish (g : Game) (controller : Player) (failed : Bool) :
    Retained g (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> intro i <;> rfl

/-- Complete resolution can only remove existing object keys, preserving the
    global object-ID ordering and uniqueness needed for later target checks. -/
theorem resolution (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (he : SpellProgram.Executed g after spell program first second failed)
    (domain : SpellNoAllocation.Program program)
    (hp : SpellPost.Post after spell pruned) (hr : r = SpellProgram.finish pruned spell.controller failed) :
    (keys r).Sublist (keys g) := by
  have one := executed g after spell program first second failed domain he
  have two := post after pruned spell hp
  rw [hr]
  have three := finish pruned spell.controller failed
  exact ((three 0).trans ((two 0).trans (one 0))).append
    ((three 1).trans ((two 1).trans (one 1)))

#print axioms resolution
#print axioms executed
end SpellObjects
