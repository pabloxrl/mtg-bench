import SpellProgramFacts

open Aeneas Aeneas.Std mtg_engine
namespace SpellPostFacts

structure Facts (before after : Game) : Prop where
  frame : after = {before with seats := after.seats,combat := after.combat}
  life : ∀ i : Fin 2, after.seats.val[i.val].life = before.seats.val[i.val].life
  library : ∀ i : Fin 2, after.seats.val[i.val].library = before.seats.val[i.val].library
  board : ∀ i : Fin 2, after.seats.val[i.val].board.val.Sublist before.seats.val[i.val].board.val
  combat : after.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries after before.combat.val

theorem post (g r : Game) (spell : StackSpell) (h : SpellPost.Post g spell r) : Facts g r := by
  obtain ⟨grave,s0,s1,hg,h0,h1,frame,combat⟩ := h
  have sub0 : s0.board.val.Sublist (SpellPost.seated g spell grave).val[0].board.val := by
    rw [h0.2.2.2.2]; exact List.filter_sublist
  have sub1 : s1.board.val.Sublist (SpellPost.seated g spell grave).val[1].board.val := by
    rw [h1.2.2.2.2]; exact List.filter_sublist
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [frame]; rfl
  · intro i
    rw [frame]
    fin_cases i <;> cases a : spell.controller <;>
      simp [SpellPost.cleared,SpellPost.seated,OpeningTransition.actorIndex,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,a,h0.1,h1.1]
  · intro i
    rw [frame]
    fin_cases i <;> cases a : spell.controller <;>
      simp [SpellPost.cleared,SpellPost.seated,OpeningTransition.actorIndex,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,a,h0.2.2.1,h1.2.2.1]
  · intro i
    rw [frame]
    fin_cases i <;> cases a : spell.controller <;>
      simp [SpellPost.cleared,SpellPost.seated,OpeningTransition.actorIndex,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,a] at sub0 sub1 ⊢
    all_goals assumption
  · rw [frame] at combat ⊢
    unfold AdvancedSurvivors.entries AdvancedSurvivors.entry AdvancedSurvivors.Blockers
      AdvancedSurvivors.live AdvancedSurvivors.board at combat ⊢
    exact combat

theorem library_player (g r : Game) (spell : StackSpell) (h : SpellPost.Post g spell r) (player : Player) :
    (TwoDeck.atPlayer r.seats (TwoDeck.player player)).library =
      (TwoDeck.atPlayer g.seats (TwoDeck.player player)).library := by
  have hf := (post g r spell h).library
  cases player
  · exact hf 0
  · exact hf 1

/-- Checked extraction removes all nonpositive-toughness and lethal creatures
    after the entire program, including destruction and temporary changes. -/
theorem stable (g r : Game) (spell : StackSpell) (h : SpellPost.Post g spell r) :
    ∀ i : Fin 2, ∀ p ∈ r.seats.val[i.val].board.val,
      SpellStateBased.dead (Array.repeat 240#usize false) p = false := by
  obtain ⟨grave,s0,s1,hg,h0,h1,frame,combat⟩ := h
  have z : ∀ p ∈ s0.board.val, SpellStateBased.dead (Array.repeat 240#usize false) p = false := by
    intro p hp
    rw [h0.2.2.2.2] at hp
    exact by simpa [SpellStateBased.survivors] using (List.mem_filter.mp hp).2
  have o : ∀ p ∈ s1.board.val, SpellStateBased.dead (Array.repeat 240#usize false) p = false := by
    intro p hp
    rw [h1.2.2.2.2] at hp
    exact by simpa [SpellStateBased.survivors] using (List.mem_filter.mp hp).2
  intro i
  rw [frame]
  fin_cases i <;> simp [SpellPost.cleared,Array.set_val_eq]
  · exact z
  · exact o

end SpellPostFacts
