import ActivatedOrdinaryStructure

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedOrdinaryPotential
open ActivatedPotential ActivatedPotentialResolution

theorem modified_board (before after : alloc.vec.Vec Permanent) (change : spells.Modification) (id : U8)
    (h : SpellModify.BoardResult before after change id) :
    after.val.map (fun p => credit p.tapped) = before.val.map (fun p => credit p.tapped) := by
  have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => credit p.tapped)) h
  simpa [List.map_map,Function.comp_def,SpellModify.changed,TwoDeck.permanent,apply_ite] using mapped

theorem modify (g after : Game) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g after change id) : Credits g after := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  have b0 := modified_board _ _ _ _ h0
  have b1 := modified_board _ _ _ _ h1
  intro i
  fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,b0,b1]

theorem destroy (g after : Game) (id : U8)
    (h : SpellDestroy.Destroyed g id after) : Credits g after := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  have b0 := (show (g.seats.val[0].board.val.filter (fun p => p.id != id)).Sublist g.seats.val[0].board.val from List.filter_sublist).map (fun p => credit p.tapped)
  have b1 := (show (g.seats.val[1].board.val.filter (fun p => p.id != id)).Sublist g.seats.val[1].board.val from List.filter_sublist).map (fun p => credit p.tapped)
  intro i
  fin_cases i <;> simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.2,h1.2]
  · exact List.Sublist.sum_le_sum b0 (fun a _ => Nat.zero_le a)
  · exact List.Sublist.sum_le_sum b1 (fun a _ => Nat.zero_le a)

theorem instruction (g after : Game) (spell : StackSpell)
    (instruction : spells.Instruction) (first second failed : Bool)
    (supported : SpellRegistry.SupportedInstruction instruction)
    (h : SpellInstruction.Effect g spell instruction first second failed after) : Credits g after := by
  cases instruction with
  | AddCounters _ _ | CreateTokens _ _ _ => simp [SpellRegistry.SupportedInstruction] at supported
  | Damage source slot quantity => cases quantity; contradiction
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact ActivatedPotentialResolution.draw g after spell amount failed h
  | Destroy slot =>
    cases slot <;> simp only [SpellRegistry.SupportedInstruction] at supported
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell .First first second with
    | none => simp only [ht] at h; rw [h.2]; intro i; rfl
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; intro i; rfl
      | Creature id => exact destroy g after id (by simpa only [ht] using h.2)
  | Modify slot change =>
    cases slot <;> simp only [SpellRegistry.SupportedInstruction] at supported
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell .First first second with
    | none => simp only [ht] at h; rw [h.2]; intro i; rfl
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; intro i; rfl
      | Creature id => exact modify g after id change (by simpa only [ht] using h.2)


theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (shape : program.second = none)
    (supported : SpellRegistry.SupportedInstruction program.first)
    (execution : SpellProgram.Executed g after spell program first second failed) : Credits g after := by
  unfold SpellProgram.Executed at execution
  split_ifs at execution
  · obtain ⟨middle,failedHead,head,tail⟩ := execution
    simp only [shape] at tail
    rw [tail.1]
    exact instruction g middle spell program.first first second failedHead supported head
  · rw [execution.1]; intro i; rfl

theorem post (g pruned : Game) (spell : StackSpell) (h : SpellPost.Post g spell pruned) : Credits g pruned := by
  obtain ⟨grave,s0,s1,hgrave,h0,h1,hframe,hcombat⟩ := h
  have kept0 := (SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    (SpellPost.seated g spell grave).val[0].board.val).map (fun p => credit p.tapped)
  have kept1 := (SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    (SpellPost.seated g spell grave).val[1].board.val).map (fun p => credit p.tapped)
  rw [← h0.2.2.2.2] at kept0
  rw [← h1.2.2.2.2] at kept1
  have bound0 := List.Sublist.sum_le_sum kept0 (fun a _ => Nat.zero_le a)
  have bound1 := List.Sublist.sum_le_sum kept1 (fun a _ => Nat.zero_le a)
  rw [hframe]
  intro i
  fin_cases i <;> cases controller : spell.controller <;>
    simp [SpellPost.cleared,SpellPost.seated,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] at bound0 bound1 ⊢
  all_goals assumption

@[step] theorem resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none) (registered : spell.card.val < 52)
    (definition : (Mana.facts spell.card).ability = .Spell program)
    (domain : SpellPost.Composition g spell program) (budget : Budget g) :
    Game.resolve_spell g spell ⦃ r => Budget r ⦄ := by
  have shape := SpellRegistry.program_shape spell.card registered program definition
  rw [SpellProgram.dispatch g spell program ordinary registered definition]
  apply WP.spec_mono (SpellPost.resolve g spell program ordinary
    domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,execution,cleaned,state⟩
  have one := executed g after spell program _ _ failed shape.1 shape.2 execution
  have two := post after pruned spell cleaned
  have frame := SpellAllocation.resolution g after pruned r spell program _ _ failed execution (SpellNoAllocation.ordinary spell.card registered program definition) cleaned state
  have credits : Credits g r := by
    rw [state]
    intro i
    have bound := le_trans (two i) (one i)
    simp only [SpellProgram.finish]
    split_ifs <;> exact bound
  have mana : r.mana = g.mana := by
    have afterFrame := (SpellConservation.executed g after spell program _ _ failed execution).1
    obtain ⟨grave,s0,s1,_,_,_,prunedFrame,_⟩ := cleaned
    rw [state]
    have same : pruned.mana = g.mana := by rw [prunedFrame]; change after.mana = g.mana; rw [afterFrame]
    simp only [SpellProgram.finish]
    split_ifs <;> exact same
  exact le_trans (decreases g r frame.1 credits frame.2.2 mana) budget

#print axioms instruction
#print axioms resolves
end ActivatedOrdinaryPotential
