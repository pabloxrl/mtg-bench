import InteractionEndCombat
import InteractionDeclareState

open Aeneas Aeneas.Std mtg_engine
namespace InteractionDeclare

def base (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with mana := Array.repeat 2#usize pool}

def attack (g : Game) (pool : interaction.ManaPool) : Game :=
  {base g pool with
    phase := .Attack, actor := g.active, priority_point := none,
    priority := ⟨g.active,g.active,false⟩}

def block (g : Game) (pool : interaction.ManaPool) : Game :=
  {base g pool with
    phase := .Block, actor := Foundation.other g.active, priority_point := none,
    priority := ⟨g.active,g.active,false⟩}

def skipped (g : Game) (pool : interaction.ManaPool) : Game :=
  {base g pool with
    actor := g.active, priority_point := some .EndCombat,
    priority := ⟨g.active,g.active,false⟩}

theorem attack_preserves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Attack) (point : g.priority_point = some .BeginningCombat)
    (live : g.outcome = none) (empty : g.stack.val = []) (pool : interaction.ManaPool) :
    TurnPreserve.Inv decks (attack g pool) := by
  have abstract : TwoDeck.abstract (attack g pool) =
      InteractionDeclareState.attack (TwoDeck.abstract (base g pool)) := by
    cases active : g.active <;> simp [attack,base,InteractionDeclareState.attack,TwoDeck.abstract,
      TwoDeck.phase,phase,TwoDeck.priorityPoint,TwoDeck.player,TwoDeck.other,Foundation.other,active]
  have hp : (TwoDeck.abstract (base g pool)).phase = .attack := by simp [TwoDeck.abstract,base,TwoDeck.phase,phase]
  have hw : (TwoDeck.abstract (base g pool)).priorityPoint = some .beginningCombat := by simp [TwoDeck.abstract,base,TwoDeck.priorityPoint,point]
  have hl : (TwoDeck.abstract (base g pool)).outcome = none := by simp [TwoDeck.abstract,base,live]
  refine ⟨⟨?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩,?_,
    SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  · rw [abstract]
    exact InteractionDeclareState.attack_valid h.valid hp (by simp [TwoDeck.abstract,base,empty]) hl
  · rw [abstract]
    exact InteractionDeclareState.attack_clock h.clock hp hw
  · rw [abstract]
    exact InteractionDeclareState.attack_draws h.draws hw

theorem block_preserves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (live : g.outcome = none) (empty : g.stack.val = []) (pool : interaction.ManaPool) :
    TurnPreserve.Inv decks (block g pool) := by
  have abstract : TwoDeck.abstract (block g pool) =
      InteractionDeclareState.block (TwoDeck.abstract (base g pool)) := by
    cases active : g.active <;> simp [block,base,InteractionDeclareState.block,TwoDeck.abstract,
      TwoDeck.phase,phase,TwoDeck.priorityPoint,TwoDeck.player,TwoDeck.other,Foundation.other,active]
  have hp : (TwoDeck.abstract (base g pool)).phase = .attack := by simp [TwoDeck.abstract,base,TwoDeck.phase,phase]
  have hw : (TwoDeck.abstract (base g pool)).priorityPoint = some .afterAttackers := by simp [TwoDeck.abstract,base,TwoDeck.priorityPoint,point]
  have hl : (TwoDeck.abstract (base g pool)).outcome = none := by simp [TwoDeck.abstract,base,live]
  refine ⟨⟨?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩,?_,
    SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  · rw [abstract]
    exact InteractionDeclareState.block_valid h.valid hp (by simp [TwoDeck.abstract,base,empty]) hl
  · rw [abstract]
    exact InteractionDeclareState.block_clock h.clock hp hw
  · rw [abstract]
    exact InteractionDeclareState.block_draws h.draws hw

theorem skipped_preserves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (live : g.outcome = none) (empty : g.stack.val = []) (pool : interaction.ManaPool) :
    TurnPreserve.Inv decks (skipped g pool) := by
  have abstract : TwoDeck.abstract (skipped g pool) =
      InteractionDeclareState.skipped (TwoDeck.abstract (base g pool)) := by
    cases active : g.active <;> simp [skipped,base,InteractionDeclareState.skipped,TwoDeck.abstract,
      TwoDeck.phase,phase,TwoDeck.priorityPoint,TwoDeck.player,TwoDeck.other,Foundation.other,active]
  have hp : (TwoDeck.abstract (base g pool)).phase = .attack := by simp [TwoDeck.abstract,base,TwoDeck.phase,phase]
  have hw : (TwoDeck.abstract (base g pool)).priorityPoint = some .afterAttackers := by simp [TwoDeck.abstract,base,TwoDeck.priorityPoint,point]
  have hl : (TwoDeck.abstract (base g pool)).outcome = none := by simp [TwoDeck.abstract,base,live]
  refine ⟨⟨?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩,?_,
    SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  · rw [abstract]
    exact InteractionDeclareState.skipped_valid h.valid hp hl
  · rw [abstract]
    exact InteractionDeclareState.skipped_clock h.clock hp hw
  · rw [abstract]
    exact InteractionDeclareState.skipped_draws h.draws hw

@[step] theorem beginning {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Attack) (point : g.priority_point = some .BeginningCombat)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r.2 = attack g pool ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances g actions (fun r => TurnPreserve.Inv decks r ∧
    ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r = attack g pool) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.1.triggers_empty)
  intro pool zero
  simp only [Game.advance_priority_window,point,InteractionEndCombat.active h.toInv,WP.spec_ok]
  exact ⟨attack_preserves h phase point live empty pool,pool,zero,rfl⟩

@[step] theorem after_attackers {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
        ((g.combat.val = [] ∧ r.2 = skipped g pool) ∨ (g.combat.val ≠ [] ∧ r.2 = block g pool)) ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances g actions (fun r => TurnPreserve.Inv decks r ∧
    ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
      ((g.combat.val = [] ∧ r = skipped g pool) ∨ (g.combat.val ≠ [] ∧ r = block g pool))) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.1.triggers_empty)
  intro pool zero
  by_cases combat : g.combat.val = []
  · rw [InteractionBoundaries.no_attackers {g with
      actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active,passed := false}} point (by simp [alloc.vec.Vec.length,combat]),WP.spec_ok]
    exact ⟨skipped_preserves h phase point live empty pool,pool,zero,Or.inl ⟨combat,rfl⟩⟩
  · rw [InteractionBoundaries.blockers {g with
      actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active,passed := false}} point (by simpa [alloc.vec.Vec.length] using combat),WP.spec_ok]
    simp only [InteractionEndCombat.active h.toInv]
    exact ⟨block_preserves h phase point live empty pool,pool,zero,Or.inr ⟨combat,rfl⟩⟩

end InteractionDeclare
