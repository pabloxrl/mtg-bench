import ActivatedOrdinaryStructure

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedOrdinaryBoard

def Bounds (p : Permanent) : Prop :=
  p.damage.val ≤ 327 ∧ (SpellTargets.permanentLand p = true → p.damage.val = 0)
def Bounded (g : Game) : Prop := ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, Bounds p

theorem modified_board (before after : alloc.vec.Vec Permanent)
    (change : spells.Modification) (id : U8)
    (h : SpellModify.BoardResult before after change id)
    (bounded : ∀ p ∈ before.val, Bounds p) : ∀ p ∈ after.val, Bounds p := by
  intro p hp
  have mem : TwoDeck.permanent p ∈ after.val.map TwoDeck.permanent := List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [h] at mem
  obtain ⟨old,hold,he⟩ := List.mem_map.mp mem
  have card := congrArg TwoDeck.Permanent.card he
  have damage := congrArg TwoDeck.Permanent.damage he
  have token := congrArg TwoDeck.Permanent.token he
  simp only [SpellModify.changed,TwoDeck.permanent,apply_ite,ite_self] at card damage token
  have cards : old.card = p.card := UScalar.eq_of_val_eq card
  simpa only [Bounds,SpellTargets.permanentLand,cards,damage,token] using bounded old hold

theorem modify (g after : Game) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g after change id) (bounded : Bounded g) : Bounded after := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  have b0 := modified_board _ _ _ _ h0 (bounded 0)
  have b1 := modified_board _ _ _ _ h1 (bounded 1)
  intro i
  fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,b0,b1]
  all_goals assumption

theorem destroy (g after : Game) (id : U8)
    (h : SpellDestroy.Destroyed g id after) (bounded : Bounded g) : Bounded after := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  have b0 : ∀ p ∈ board0.val, Bounds p := by
    rw [h0.2]; intro p hp
    exact bounded 0 p (List.mem_filter.mp hp).1
  have b1 : ∀ p ∈ board1.val, Bounds p := by
    rw [h1.2]; intro p hp
    exact bounded 1 p (List.mem_filter.mp hp).1
  intro i
  fin_cases i <;> simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,b0,b1]
  all_goals assumption

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (h : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed after)
    (bounded : Bounded g) : Bounded after := by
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
theorem instruction (g after : Game) (spell : StackSpell)
    (instruction : spells.Instruction) (first second failed : Bool)
    (supported : SpellRegistry.SupportedInstruction instruction)
    (h : SpellInstruction.Effect g spell instruction first second failed after)
    (bounded : Bounded g) : Bounded after := by
  cases instruction with
  | AddCounters _ _ | CreateTokens _ _ _ => simp [SpellRegistry.SupportedInstruction] at supported
  | Damage source slot quantity => cases quantity; contradiction
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact draw g after spell amount failed h bounded
  | Destroy slot =>
    cases slot <;> simp only [SpellRegistry.SupportedInstruction] at supported
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell .First first second with
    | none => simp only [ht] at h; rw [h.2]; exact bounded
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; exact bounded
      | Creature id => exact destroy g after id (by simpa only [ht] using h.2) bounded
  | Modify slot change =>
    cases slot <;> simp only [SpellRegistry.SupportedInstruction] at supported
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell .First first second with
    | none => simp only [ht] at h; rw [h.2]; exact bounded
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; exact bounded
      | Creature id => exact modify g after id change (by simpa only [ht] using h.2) bounded

theorem post (g pruned : Game) (spell : StackSpell)
    (h : SpellPost.Post g spell pruned) (bound : Bounded g) : Bounded pruned := by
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

theorem finish (g : Game) (controller : Player) (failed : Bool)
    (h : Bounded g) : Bounded (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact h


theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (shape : program.second = none)
    (supported : SpellRegistry.SupportedInstruction program.first)
    (execution : SpellProgram.Executed g after spell program first second failed)
    (bounds : Bounded g) : Bounded after := by
  unfold SpellProgram.Executed at execution
  split_ifs at execution
  · obtain ⟨middle,failedHead,head,tail⟩ := execution
    simp only [shape] at tail
    rw [tail.1]
    exact instruction g middle spell program.first first second failedHead supported head bounds
  · rw [execution.1]; exact bounds

@[step] theorem resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none) (registered : spell.card.val < 52)
    (definition : (Mana.facts spell.card).ability = .Spell program)
    (domain : SpellPost.Composition g spell program) (bounds : Bounded g) :
    Game.resolve_spell g spell ⦃ r => Bounded r ⦄ := by
  have shape := SpellRegistry.program_shape spell.card registered program definition
  rw [SpellProgram.dispatch g spell program ordinary registered definition]
  apply WP.spec_mono (SpellPost.resolve g spell program ordinary
    domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,execution,cleaned,state⟩
  rw [state]
  exact finish pruned spell.controller failed
    (post after pruned spell cleaned (executed g after spell program _ _ failed shape.1 shape.2 execution bounds))

#print axioms modified_board
#print axioms instruction
#print axioms resolves
end ActivatedOrdinaryBoard
