import SpellRegistry
import SpellObjects

open Aeneas Aeneas.Std mtg_engine
namespace SpellTemporaryBounds

def Stats (limit : Int) (p : Permanent) : Prop :=
  0 ≤ p.temporary.power.val ∧ p.temporary.power.val ≤ limit ∧
  0 ≤ p.temporary.toughness.val ∧ p.temporary.toughness.val ≤ limit

def Bounded (limit : Int) (g : Game) : Prop :=
  ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, Stats limit p

theorem weaken (limit : Int) (g : Game) (h : Bounded limit g) : Bounded (limit + 4) g := by
  intro i p hp
  have t := h i p hp
  simp only [Stats] at *
  omega

theorem modified_board (limit : Int) (before after : alloc.vec.Vec Permanent)
    (change : spells.Modification) (id : U8)
    (h : SpellModify.BoardResult before after change id)
    (bounded : ∀ p ∈ before.val, Stats limit p)
    (amount : 0 ≤ change.power.val ∧ change.power.val ≤ 4 ∧
      0 ≤ change.toughness.val ∧ change.toughness.val ≤ 4) :
    ∀ p ∈ after.val, Stats (limit + 4) p := by
  intro p hp
  have mem : TwoDeck.permanent p ∈ after.val.map TwoDeck.permanent := List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [h] at mem
  obtain ⟨old,hold,he⟩ := List.mem_map.mp mem
  have bound := bounded old hold
  have pow := congrArg TwoDeck.Permanent.temporaryPower he
  have tough := congrArg TwoDeck.Permanent.temporaryToughness he
  simp only [SpellModify.changed,TwoDeck.permanent,apply_ite] at pow tough
  simp only [Stats] at bound ⊢
  split_ifs at pow tough <;> omega

theorem modify (limit : Int) (g after : Game) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g after change id) (bounded : Bounded limit g)
    (amount : 0 ≤ change.power.val ∧ change.power.val ≤ 4 ∧
      0 ≤ change.toughness.val ∧ change.toughness.val ≤ 4) : Bounded (limit + 4) after := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  have b0 := modified_board limit _ _ _ _ h0 (bounded 0) amount
  have b1 := modified_board limit _ _ _ _ h1 (bounded 1) amount
  intro i
  fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,b0,b1]
  all_goals assumption

theorem destroy (limit : Int) (g after : Game) (id : U8)
    (h : SpellDestroy.Destroyed g id after) (bounded : Bounded limit g) : Bounded limit after := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  have b0 : ∀ p ∈ board0.val, Stats limit p := by
    rw [h0.2]; intro p hp
    exact bounded 0 p (List.mem_filter.mp hp).1
  have b1 : ∀ p ∈ board1.val, Stats limit p := by
    rw [h1.2]; intro p hp
    exact bounded 1 p (List.mem_filter.mp hp).1
  intro i
  fin_cases i <;> simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,b0,b1]
  all_goals assumption

/-- Damage changes marked damage only, preserving temporary characteristics. -/
theorem damage_seat (limit : Int) (s r : Seat) (id : U8) (amount : U16)
    (h : InteractionCreatureTargets.SeatEffect s r id amount)
    (bounded : ∀ p ∈ s.board.val, Stats limit p) :
    ∀ p ∈ r.board.val, Stats limit p := by
  intro p hp
  have mapped : TwoDeck.permanent p ∈ r.board.val.map TwoDeck.permanent := List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [h.2.2.2.2] at mapped
  obtain ⟨old,present,eq⟩ := List.mem_map.mp mapped
  have bound := bounded old present
  have power := congrArg TwoDeck.Permanent.temporaryPower eq
  have toughness := congrArg TwoDeck.Permanent.temporaryToughness eq
  simp only [InteractionCreatureDamage.marked,TwoDeck.permanent,apply_ite] at power toughness
  simp only [Stats] at bound ⊢
  omega

theorem damage (limit : Int) (g after : Game) (target : Target) (amount : U16)
    (h : SpellDamage.Effect g target amount after) (bounded : Bounded limit g) : Bounded limit after := by
  cases target with
  | Player player =>
    obtain ⟨life,hl,rfl⟩ := h
    intro i
    fin_cases i <;> cases player <;> simp [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] <;> first | exact bounded 0 | exact bounded 1
  | Creature id =>
    simp only [SpellDamage.Effect] at h
    split_ifs at h with legal
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := h
      have b0 := damage_seat limit _ _ _ _ h0 (bounded 0)
      have b1 := damage_seat limit _ _ _ _ h1 (bounded 1)
      intro i
      fin_cases i <;> simp [Array.set_val_eq,b0,b1]
      all_goals assumption
    · subst after; exact bounded

theorem draw (limit : Int) (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (h : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed after)
    (bounded : Bounded limit g) : Bounded limit after := by
  obtain ⟨s,hd,rfl⟩ := h
  intro i
  have b0 := bounded 0
  have b1 := bounded 1
  simp at b0 b1
  fin_cases i <;> cases hc : spell.controller <;>
    simp [hd.2.2.2.2.2.1,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc,b0,b1]
  all_goals assumption

/-- The selected instruction adds at most four to either temporary statistic;
    illegal targets, drawing and destruction do not increase the statistics. -/
theorem instruction (limit : Int) (g after : Game) (spell : StackSpell)
    (instruction : spells.Instruction) (first second failed : Bool)
    (supported : SpellRegistry.SupportedInstruction instruction)
    (h : SpellInstruction.Effect g spell instruction first second failed after)
    (bounded : Bounded limit g) : Bounded (limit + 4) after := by
  cases instruction with
  | AddCounters _ _ | CreateTokens _ _ _ => contradiction
  | Damage source slot quantity => cases quantity; contradiction
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact weaken limit after (draw limit g after spell amount failed h bounded)
  | Destroy slot =>
    cases slot <;> simp only [SpellRegistry.SupportedInstruction] at supported
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell .First first second with
    | none => simp only [ht] at h; rw [h.2]; exact weaken limit g bounded
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; exact weaken limit g bounded
      | Creature id => exact weaken limit after (destroy limit g after id (by simpa only [ht] using h.2) bounded)
  | Modify slot change =>
    cases slot <;> simp only [SpellRegistry.SupportedInstruction] at supported
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell .First first second with
    | none => simp only [ht] at h; rw [h.2]; exact weaken limit g bounded
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; exact weaken limit g bounded
      | Creature id => exact modify limit g after id change (by simpa only [ht] using h.2) bounded supported

theorem post (limit : Int) (g pruned : Game) (spell : StackSpell)
    (h : SpellPost.Post g spell pruned) (bound : Bounded limit g) : Bounded limit pruned := by
  obtain ⟨grave,s0,s1,hgrave,h0,h1,hframe,hcombat⟩ := h
  have b0 := bound 0
  have b1 := bound 1
  simp at b0 b1
  have kept0 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    (SpellPost.seated g spell grave).val[0].board.val
  have kept1 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    (SpellPost.seated g spell grave).val[1].board.val
  rw [← h0.2.2.2.2] at kept0
  rw [← h1.2.2.2.2] at kept1
  rw [hframe]
  intro i
  fin_cases i <;> cases hc : spell.controller
  all_goals
    simp [SpellPost.cleared,SpellPost.seated,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc] at kept0 kept1 ⊢
  all_goals intro p hp
  all_goals first | exact b0 p (kept0.subset hp) | exact b1 p (kept1.subset hp)

theorem finish (limit : Int) (g : Game) (controller : Player) (failed : Bool)
    (h : Bounded limit g) : Bounded limit (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact h

#print axioms post
#print axioms instruction
end SpellTemporaryBounds
