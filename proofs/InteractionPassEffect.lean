import InteractionPriorityInvariant
import SpellProgramFrame

open Aeneas Aeneas.Std mtg_engine
namespace InteractionPassEffect

/-- Independent resolution effects retain the announced target list and apply
    instructions in order before simultaneous deaths and combat pruning. -/
def Resolution (g : Game) (spell : StackSpell) (r : Game) : Prop :=
  ((∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second) ∧
      (∀ program, (Mana.facts spell.card).ability ≠ .Spell program) ∧
      InteractionResolver.CreatureResult g spell r) ∨
  (∃ (first second : U16) (after pruned : Game),
    (Mana.facts spell.card).ability = .Damage first second ∧
    InteractionEffects.Effects g spell.targets first second after ∧
    InteractionResolutionState.Post after spell pruned ∧
    r = InteractionDamageResolution.finish pruned) ∨
  ∃ (program : spells.Program) (after : Game) (failed : Bool) (pruned : Game),
    (Mana.facts spell.card).ability = .Spell program ∧
    SpellProgram.Executed g after spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed ∧
    SpellPost.Post after spell pruned ∧ r = SpellProgram.finish pruned spell.controller failed

def Resolved (g r : Game) : Prop :=
  ∃ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (resolved : Game),
    rest.val ++ [spell] = g.stack.val ∧
    Resolution (InteractionStack.popped g rest) spell resolved ∧
    r = {resolved with actor := resolved.active}

def Entered (g r : Game) : Prop :=
  ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r = InteractionUpkeep.entered g pool

def Blockers (g r : Game) : Prop :=
  ∃ (pool : interaction.ManaPool) (initial : Game),
    InteractionMana.amounts pool = List.replicate 6 0 ∧
    initial.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly g) ∧
    initial = {AdvancedGameDomain.prepare (InteractionBlockBoundary.canonical g pool) with
      early_participants := initial.early_participants,
      first_damage_step := !initial.early_participants.val.isEmpty} ∧
    AdvancedAdvance.Transition initial r

def Resumed (g r : Game) : Prop :=
  ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
    AdvancedAdvance.Transition (InteractionResumeCombat.closed (InteractionResumeInvariant.reset g pool)) r

/-- Empty-stack priority advances exactly one turn/combat boundary. Pool
    emptying is explicit in each effect, and damage never skips a response window. -/
def Boundary (g r : Game) : Prop :=
  match g.priority_point with
  | none => if g.phase = .Main1 then CombatInvariant.EnterEffect g r else TurnAPI.EndEffect g r
  | some .Upkeep => if g.turn = 1#u16 then Entered g r else InteractionUpkeep.Effect g r
  | some .Draw => Entered g r
  | some .BeginningCombat => ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r = InteractionDeclare.attack g pool
  | some .AfterAttackers => ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
      ((g.combat.val = [] ∧ r = InteractionDeclare.skipped g pool) ∨
       (g.combat.val ≠ [] ∧ r = InteractionDeclare.block g pool))
  | some .AfterBlockers => Blockers g r
  | some .AfterFirstDamage => Resumed g r
  | some .AfterDamage => ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r = InteractionEndCombat.ended g pool
  | some .EndCombat => ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r = InteractionEndCombat.finished g pool
  | some .EndStep => ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
      TurnCleanup.Effect {InteractionEndStep.closed g pool with phase := .Cleanup} r

def Effect (g r : Game) : Prop :=
  if g.priority.passed then
    if g.stack.val = [] then Boundary g r else Resolved g r
  else r = {g with
    actor := InteractionPriority.other g.actor,
    priority := {g.priority with holder := InteractionPriority.other g.actor,passed := true}}

@[step] theorem resolution {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (stack : g.stack.val = rest.val ++ [spell]) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      Resolution (InteractionStack.popped g rest) spell r ⦄ := by
  by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
  · obtain ⟨first,second,ability⟩ := damage
    apply WP.spec_mono (InteractionResolutionDomain.damage h.toInv rest spell stack first second ability)
    rintro r ⟨pruned,result,active,remaining,mana,protocol,stable,after,effect,post⟩
    exact Or.inr (Or.inl ⟨first,second,after,pruned,ability,effect,post,result⟩)
  · have creature : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second := by
      intro first second ability
      exact damage ⟨first,second,ability⟩
    by_cases program : ∃ p, (Mana.facts spell.card).ability = .Spell p
    · obtain ⟨p,ability⟩ := program
      apply WP.spec_mono (SpellProgramFrame.raw h.toInv rest spell stack p ability)
      rintro r ⟨after,failed,pruned,effect,post,result⟩
      exact Or.inr (Or.inr ⟨p,after,failed,pruned,ability,effect,post,result⟩)
    · have noProgram : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p := by
        intro p ability; exact program ⟨p,ability⟩
      apply WP.spec_mono (DeploymentResolveInvariant.resolves h phase priority live rest spell stack creature noProgram)
      exact fun _ hr => Or.inl ⟨creature,noProgram,hr.2⟩

@[step] theorem blockers {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Blockers g r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances g actions (Blockers g) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed
    (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  have base := InteractionBlockBoundary.preserves h phase point live empty pool
  have checked : Game.advance_priority_window (InteractionCombatAdvance.opened (InteractionBlockBoundary.canonical g pool) .AfterBlockers)
      ⦃ r => Blockers g r ⦄ := by
    apply WP.spec_mono (AdvancedFinish.after_blockers base.toInv rfl rfl rfl)
    rintro r ⟨initial,snapshot,frame,transition,clock⟩
    exact ⟨pool,initial,zero,snapshot,frame,transition⟩
  simpa [InteractionBlockBoundary.canonical,InteractionCombatAdvance.opened,
    InteractionEndCombat.active h.toInv,phase,point] using checked

@[step] theorem resumed {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (normal : g.first_damage_step = false) (live : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Resumed g r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances g actions (Resumed g) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed
    (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  have base := InteractionResumeInvariant.reset_preserves h phase point live pool
  have checked : Game.advance_damage (InteractionResumeCombat.closed (InteractionResumeInvariant.reset g pool))
      ⦃ r => Resumed g r ⦄ := by
    apply WP.spec_mono (InteractionResumeCombat.advance base.toInv phase point rfl rfl rfl normal empty live)
    exact fun _ hr => ⟨pool,zero,hr.2⟩
  simpa [Game.advance_priority_window,point,InteractionResumeCombat.closed,
    InteractionResumeInvariant.reset,InteractionEndCombat.active h.toInv] using checked

@[step] theorem closes {decks g} (h : TurnPreserve.Inv decks g)
    (window : InteractionControl.Window g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => Boundary g r.2 ⦄ := by
  have stage := InteractionControl.priority_phase window priority
  cases point : g.priority_point with
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    rcases phase with phase | phase
    · simp only [Boundary,point,phase,↓reduceIte]
      apply WP.spec_mono (CombatInvariant.enter_attack g (DeploymentInvariant.domain h.toInv (Or.inl phase) point live) phase passed empty)
      exact fun _ hr => hr.2
    · simp only [Boundary,point,phase,reduceCtorEq,↓reduceIte]
      apply WP.spec_mono (TurnAPI.pass_main2 g (DeploymentInvariant.domain h.toInv (Or.inr phase) point live) phase passed empty)
      exact fun _ hr => hr.2
  | some w =>
    cases w <;> simp only [InteractionControl.Window,point] at window <;> simp only [Boundary,point]
    case Upkeep =>
      by_cases first : g.turn = 1#u16
      · simp only [first,↓reduceIte]
        apply WP.spec_mono (InteractionUpkeep.enter_main h window (Or.inl ⟨point,first⟩) live passed empty)
        exact fun _ hr => hr.2.2
      · simp only [first,↓reduceIte]
        apply WP.spec_mono (InteractionUpkeep.accepted h window point live first passed empty)
        exact fun _ hr => hr.2.2
    case Draw =>
      apply WP.spec_mono (InteractionUpkeep.enter_main h window (Or.inr point) live passed empty)
      exact fun _ hr => hr.2.2
    case BeginningCombat =>
      apply WP.spec_mono (InteractionDeclare.beginning h window point live passed empty)
      exact fun _ hr => hr.2.2
    case AfterAttackers =>
      apply WP.spec_mono (InteractionDeclare.after_attackers h window point live passed empty)
      exact fun _ hr => hr.2.2
    case AfterBlockers =>
      apply WP.spec_mono (blockers h window point live passed empty)
      exact fun _ hr => hr.2
    case AfterFirstDamage =>
      apply WP.spec_mono (resumed h window.1 point window.2 live passed empty)
      exact fun _ hr => hr.2
    case AfterDamage =>
      apply WP.spec_mono (InteractionEndCombat.after_damage h.toInv stage point live passed empty)
      exact fun _ hr => hr.2
    case EndCombat =>
      apply WP.spec_mono (InteractionEndCombat.end_combat h.toInv stage point live passed empty)
      exact fun _ hr => hr.2
    case EndStep =>
      apply WP.spec_mono (InteractionEndStep.accepted h window point live passed empty)
      exact fun _ hr => hr.2.2

/-- Actual Pass refines an independent three-way effect: offer priority,
    resolve exactly one LIFO object, or advance one empty-stack boundary. -/
@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (window : InteractionControl.Window g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) :
    Game.apply g g.actor .Pass ⦃ r => Effect g r.2 ⦄ := by
  have stage := InteractionControl.priority_phase window priority
  cases passed : g.priority.passed with
  | false =>
    simp only [Effect,passed,Bool.false_eq_true,↓reduceIte]
    apply WP.spec_mono (InteractionWaitInvariant.passes h stage priority live passed)
    exact fun _ hr => hr.2.2
  | true =>
    simp only [Effect,passed,↓reduceIte]
    by_cases empty : g.stack.val = []
    · simp only [empty,↓reduceIte]
      exact closes h window priority live passed empty
    · simp only [empty,↓reduceIte]
      obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
      apply WP.spec_mono (InteractionPass.resolves g actions
        (fun r => ∃ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
          rest.val ++ [spell] = g.stack.val ∧ Resolution (InteractionStack.popped g rest) spell r)
        live menu (InteractionWaitInvariant.pass_member g live priority actions.val members)
        (InteractionWaitInvariant.holder h.toInv stage priority) passed
        (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty) ?_)
      · rintro ⟨result,r⟩ ⟨ok,resolved,⟨rest,spell,stack,effect⟩,frame⟩
        exact ⟨rest,spell,resolved,stack,effect,frame⟩
      · intro rest spell stack
        apply WP.spec_mono (resolution h stage priority live rest spell stack.symm)
        exact fun _ effect => ⟨rest,spell,stack,effect⟩

end InteractionPassEffect
