import ActivatedResourceFrames

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResourceResolution
open SpellResource SpellResourcePost

theorem damage_stats (s r : Seat) (id : U8) (amount : U16)
    (h : InteractionCreatureTargets.SeatEffect s r id amount) :
    r.board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) =
      s.board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) := by
  have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => (p.temporaryPower,p.temporaryToughness))) h.2.2.2.2
  simpa [List.map_map,Function.comp_def,InteractionCreatureDamage.marked,TwoDeck.permanent] using mapped

theorem damage (g after : Game) (target : Target) (amount : U16)
    (h : SpellDamage.Effect g target amount after) (budget : Budget g) : Budget after := by
  apply SpellResourceAllocation.statistics_eq g after budget
  · cases target with
    | Player player =>
      obtain ⟨life,hl,rfl⟩ := h
      cases player <;> simp [objects,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
    | Creature id =>
      simp only [SpellDamage.Effect] at h
      split_ifs at h with legal
      · obtain ⟨s0,s1,rfl,h0,h1⟩ := h
        have one := damage_stats _ _ _ _ h0
        have two := damage_stats _ _ _ _ h1
        simpa [objects,Array.set_val_eq,List.map_append] using congrArg₂ List.append one two
      · subst after; rfl
  · cases target with
    | Player player =>
      obtain ⟨life,hl,rfl⟩ := h
      cases player <;> simp [graveCredit,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
    | Creature id =>
      simp only [SpellDamage.Effect] at h
      split_ifs at h with legal
      · obtain ⟨s0,s1,rfl,h0,h1⟩ := h
        simp [graveCredit,Array.set_val_eq,h0.2.2.2.1,h1.2.2.2.1]
      · subst after; rfl

theorem growth (g after : Game) (h : Growth g after 0) (budget : Budget g) : Budget after := by
  have bp := budget.power
  have bt := budget.toughness
  have ep := h.power
  have et := h.toughness
  have gr := h.grave
  exact ⟨h.nonnegative,by omega,by omega⟩

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (selected : ActivatedRegistry.SelectedProgram program)
    (execution : SpellProgram.Executed g after spell program first second failed)
    (budget : Budget g) : Budget after := by
  unfold SpellProgram.Executed at execution
  split_ifs at execution
  · obtain ⟨middle,failedHead,head,tail⟩ := execution
    simp only [selected.1] at tail
    rw [tail.1]
    rcases selected.2 with damage | draw
    · rw [damage.2] at head
      change failedHead = false ∧ _ at head
      have effect := head.2
      cases choice : SpellInstruction.selected spell .First first second with
      | none =>
        simp only [choice] at effect
        rw [effect]; exact budget
      | some target =>
        simp only [choice] at effect
        exact ActivatedResourceResolution.damage g middle target 1#u16 effect budget
    · rw [draw.2] at head
      exact growth g middle (SpellResourceInstruction.draw g middle spell 1#u16 first second failedHead head budget.nonnegative) budget
  · rw [execution.1]; exact budget

theorem post (g pruned : Game) (h : ActivatedPost.Post g pruned) (budget : Budget g) : Budget pruned := by
  obtain ⟨s0,s1,h0,h1,frame,combat⟩ := h
  have sub0 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false) g.seats.val[0].board.val
  have sub1 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false) g.seats.val[1].board.val
  rw [← h0.2.2.2.2] at sub0
  rw [← h1.2.2.2.2] at sub1
  have subset : (objects pruned).Sublist (objects g) := by
    rw [frame]
    simpa [objects,ActivatedPost.cleared,Array.set_val_eq] using sub0.append sub1
  have grave : graveCredit g ≤ graveCredit pruned := by
    rw [frame]
    simp [graveCredit,ActivatedPost.cleared,Array.set_val_eq,h0.2.2.2.1,h1.2.2.2.1,credits]
    omega
  exact growth g pruned (removed g pruned budget.nonnegative subset grave) budget

@[step] theorem resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (selected : ActivatedRegistry.SelectedProgram program)
    (domain : ActivatedPost.Composition g spell program) (budget : Budget g) :
    Game.resolve_spell g spell ⦃ r => Budget r ⦄ := by
  rw [ActivatedResolution.dispatch g spell source program payload]
  apply WP.spec_mono (ActivatedPost.resolve g spell program source payload
    domain.targets domain.head domain.next domain.post)
  intro r h
  obtain ⟨after,failed,pruned,execution,cleaned,state⟩ := h
  have afterBudget := executed g after spell program _ _ failed selected execution budget
  have prunedBudget := post after pruned cleaned afterBudget
  rw [state]
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨prunedBudget.nonnegative,prunedBudget.power,prunedBudget.toughness⟩

#print axioms damage
#print axioms executed
#print axioms post
#print axioms resolves
end ActivatedResourceResolution
