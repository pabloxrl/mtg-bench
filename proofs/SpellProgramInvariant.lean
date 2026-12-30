import SpellProgramFinish
import CombatSnapshot

open Aeneas Aeneas.Std mtg_engine
namespace SpellProgramInvariant
open SpellProgramStructural

theorem fresh {decks g} (h : DeploymentInvariant.Inv decks g) : InteractionIdentity.Fresh g := by
  have ids : InteractionIdentity.ids g = TwoDeck.boardIds (TwoDeck.abstract g) := by
    simp [InteractionIdentity.ids,TwoDeck.boardIds,TwoDeck.abstract,TwoDeck.seat,
      TwoDeck.atPlayer,TwoDeck.permanent,List.map_map,Function.comp_def]
  refine ⟨?_,?_⟩
  · intro id hi; exact h.valid.2.2.1 id (ids ▸ hi)
  · rw [ids]; exact h.valid.2.1

theorem allocation {decks g} (h : DeploymentInvariant.Inv decks g) : InteractionObjectBudget.Budget g := by
  simpa [InteractionObjectBudget.Budget,InteractionObjectBudget.used,DeploymentState.Budget,
    DeploymentState.used,TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer] using h.budget

theorem preserves {decks g rest spell after pruned program first second failed}
    (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (stack : g.stack.val = rest.val ++ [spell]) (hc : spell.card.val < 52)
    (ability : (Mana.facts spell.card).ability = .Spell program)
    (effect : SpellProgram.Executed (InteractionStack.popped g rest) after spell program first second failed)
    (post : SpellPost.Post after spell pruned)
    (conserved : InteractionInventory.Conserved (fun p => decks (TwoDeck.player p)) pruned)
    (budget : InteractionObjectBudget.Budget (SpellProgram.finish pruned spell.controller failed)) :
    TurnPreserve.Inv decks (closed (SpellProgram.finish pruned spell.controller failed)) := by
  have d := SpellProgramState.data _ after pruned spell program first second failed hc ability effect post
  have valid := SpellProgramStructural.valid h.toInv phase priority live stack hc ability effect post conserved
  have resources := SpellResourceResolution.complete (InteractionStack.popped g rest) after pruned
    (SpellProgram.finish pruned spell.controller failed) spell program first second failed hc ability effect post rfl
    (show InteractionIdentity.Fresh (InteractionStack.popped g rest) from ⟨(fresh h.toInv).below,(fresh h.toInv).unique⟩)
    (SpellResourceAllocation.seats_eq _ _ h.resources rfl)
  have boards := SpellBoardTypes.post after pruned spell
    (SpellBoardTypes.executed (InteractionStack.popped g rest) after spell program first second failed
      (SpellBoardTypes.seats_eq _ _ h.permanents rfl)
      (SpellNoAllocation.ordinary spell.card hc program ability) effect) post
  have noalloc := SpellNoAllocation.ordinary spell.card hc program ability
  have shape := SpellRegistry.program_shape spell.card hc program ability
  have nocounters : SpellCounterBound.Program program :=
    ⟨SpellCounterBound.supported _ shape.2,by intro i hi; simp [shape.1] at hi⟩
  have afterPhysical := SpellPhysical.preserved (InteractionStack.popped g rest) after spell program first second failed noalloc (show SpellPhysical.Physical (InteractionStack.popped g rest) from h.plain.1) effect
  have afterCounters := SpellCounterBound.preserved 0 (InteractionStack.popped g rest) after spell program first second failed nocounters (show SpellCounterBound.Bounded 0 (InteractionStack.popped g rest) from h.plain.2) effect
  have retained := (SpellPostFacts.post after pruned spell post).board
  have plain : DeploymentPlain.Plain pruned := by
    constructor <;> intro i p hp
    · exact afterPhysical i p ((retained i).subset hp)
    · exact afterCounters i p ((retained i).subset hp)
  have finalPlain : DeploymentPlain.Plain (closed (SpellProgram.finish pruned spell.controller failed)) := by
    rw [SpellProgramFinish.frame]
    exact plain
  have triggers : (closed (SpellProgram.finish pruned spell.controller failed)).triggers.pending.val = [] := by
    rw [SpellProgramFinish.frame,d.frame]
    exact h.triggers_empty
  refine ⟨⟨SpellProgramFinish.valid valid (alive h.toInv live d) spell.controller failed d.empty,?_,?_,
    SpellResourceAllocation.seats_eq _ _ resources rfl,triggers,finalPlain,h.legacy⟩,?_,
    SpellBoardTypes.seats_eq _ _ (SpellBoardTypes.finish pruned spell.controller failed boards) rfl⟩
  · simpa [InteractionObjectBudget.Budget,InteractionObjectBudget.used,DeploymentState.Budget,
      DeploymentState.used,TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer,closed] using budget
  · have clock : TwoDeck.LifeClock (TwoDeck.abstract (closed pruned)) := by
      rw [abstract_closed h.toInv live stack d]
      apply InteractionDamageState.clock h.clock
      intro p
      cases p
      · exact le_of_eq (congrArg UScalar.val (d.life_player .One))
      · exact le_of_eq (congrArg UScalar.val (d.life_player .Two))
    rw [SpellProgramFinish.frame]
    cases point : pruned.priority_point <;> cases phase : pruned.phase <;>
      simpa [TwoDeck.LifeClock,TwoDeck.abstract,closed,TwoDeck.lifeCeiling,
        TwoDeck.combatAllowance,point,phase] using clock
  · apply SpellResultState.draws h.draws (by simp [TwoDeck.abstract,live])
    · rw [SpellProgramFinish.frame,d.frame]; rfl
    · rw [SpellProgramFinish.frame,d.frame]; rfl
    · intro p
      rw [SpellProgramFinish.frame]
      cases p
      · have bound := d.library 0
        change pruned.seats.val[0].library.val.length ≤ g.seats.val[0].library.val.length at bound
        simpa [TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer] using bound
      · have bound := d.library 1
        change pruned.seats.val[1].library.val.length ≤ g.seats.val[1].library.val.length at bound
        simpa [TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer] using bound

/-- The selected spell branch derives every instruction, postprocessing and
    resource premise from the initialized and preserved whole-game invariant. -/
@[step] theorem resolves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none) (stack : g.stack.val = rest.val ++ [spell])
    (program : spells.Program) (ability : (Mana.facts spell.card).ability = .Spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => TurnPreserve.Inv decks (closed r) ⦄ := by
  have inventory := SpellInventoryBridge.conserved h.valid
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have hc : spell.card.val < 52 := InteractionInventory.supported_legacy _ g inventory
    (fun p => h.legacy (TwoDeck.player p)) spell.controller spell.card
    (List.mem_append_right _ (InteractionInventory.stack_card_mem g spell member))
  have temp := DeploymentInvariant.temporary_bound h.toInv
  have wide : SpellTemporaryBounds.Bounded 320 g := by
    intro i p hp
    have bound := temp i p hp
    simp only [SpellTemporaryBounds.Stats] at bound ⊢
    omega
  have combat := CombatInvariant.combat_bound h.toInv
  have blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40 := by
    intro c hc
    exact ((CombatSnapshot.domain h.toInv).references c hc).2.1
  have domain := SpellDomain.popped_composition _ g inventory (allocation h.toInv) (fresh h.toInv)
    rest spell stack wide (fun i p hp => by have zero := h.plain.2 i p hp; omega)
    (fun i p hp => by
      fin_cases i
      · exact ((h.valid.1 .one).2.2.2.2.2.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
      · exact ((h.valid.1 .two).2.2.2.2.2.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).1)
    combat blockers program hc ability
  have raw := SpellPost.resolve (InteractionStack.popped g rest) spell program ordinary domain.targets domain.head domain.next domain.post
  rw [← SpellProgram.dispatch _ spell program ordinary hc ability] at raw
  apply WP.spec_mono (WP.spec_and raw (WP.spec_and
    (SpellResolutionInventory.preserves _ g inventory rest spell ordinary stack program ability (SpellNoAllocation.ordinary spell.card hc program ability) h.plain.1 domain)
    (SpellAllocation.preserves _ g inventory (allocation h.toInv) rest spell ordinary stack program ability (SpellNoAllocation.ordinary spell.card hc program ability) h.plain.1 domain)))
  rintro r ⟨⟨after,failed,pruned,effect,post,result⟩,conserved,budget⟩
  have before : InteractionInventory.Conserved (fun p => decks (TwoDeck.player p)) pruned := by
    intro p
    have hp := conserved p
    rw [result,SpellResolutionInventory.finish] at hp
    exact hp
  rw [result] at budget ⊢
  exact preserves h phase priority live stack hc ability effect post before budget

#print axioms resolves
end SpellProgramInvariant
