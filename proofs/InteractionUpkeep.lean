import TurnDraw
import InteractionEndCombat
import InteractionUpkeepState

open Aeneas Aeneas.Std mtg_engine
namespace InteractionUpkeep
open InteractionDraw OpeningTransition

def base (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with mana := Array.repeat 2#usize pool}

def failed (g : Game) (pool : interaction.ManaPool) : Game :=
  {base g pool with
    phase := .Main1, actor := g.active, priority_point := none,
    priority := ⟨g.active,g.active,false⟩,
    outcome := some ⟨some (Foundation.other g.active),.EmptyLibrary⟩}

def drawn (g : Game) (pool : interaction.ManaPool) (lib hand : alloc.vec.Vec cards.Card) : Game :=
  {base g pool with
    seats := g.seats.set (actorIndex g.active) {activeSeat g with library := lib,hand},
    phase := .Main1, actor := g.active, priority_point := some .Draw,
    priority := ⟨g.active,g.active,false⟩}

def Effect (g r : Game) : Prop :=
  ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
    (((activeSeat g).library.val = [] ∧ r = failed g pool) ∨
    ∃ (lib hand : alloc.vec.Vec cards.Card) (c : cards.Card),
      lib.val ++ [c] = (activeSeat g).library.val ∧
      hand.val = (activeSeat g).hand.val ++ [c] ∧ r = drawn g pool lib hand)

@[step] theorem upkeep {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (live : g.outcome = none) (later : g.turn ≠ 1#u16)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Effect g r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h)
  apply InteractionPass.advances g actions (Effect g) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h (by simp [phase]) priority) passed (by simp [alloc.vec.Vec.length,empty]) ?_
    (by
      rintro r ⟨pool,zero,effect⟩
      rcases effect with ⟨_,rfl⟩ | ⟨lib,hand,c,_,_,rfl⟩
      all_goals exact h.triggers_empty)
  intro pool zero
  simp only [Game.advance_priority_window,point,later,↓reduceIte]
  step with TurnDraw.draws {g with
    actor := g.active, priority_point := none,
    mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active,passed := false}} (by
    simpa [TwoDeck.abstract,TwoDeck.seat,activeSeat] using
      (h.valid.1 (TwoDeck.player g.active)).2.2.1) (by
    simpa [TwoDeck.abstract,TwoDeck.seat,activeSeat] using
      (h.valid.1 (TwoDeck.player g.active)).2.2.2.1) as ⟨r,effect⟩
  rcases effect with ⟨library,rfl⟩ | ⟨lib,hand,c,library,cards,rfl⟩
  · simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte,WP.spec_ok]
    exact ⟨pool,zero,Or.inl ⟨library,by simp [failed,base,InteractionEndCombat.active h]⟩⟩
  · simp only [live,Option.isNone_none,↓reduceIte,
      Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
    exact ⟨pool,zero,Or.inr ⟨lib,hand,c,library,cards,by simp [drawn,base,live,activeSeat]⟩⟩

theorem abstract_failed (g : Game) (pool : interaction.ManaPool) :
    TwoDeck.abstract (failed g pool) = InteractionUpkeepState.failed (TwoDeck.abstract (base g pool)) := by
  cases active : g.active <;> simp [failed,base,InteractionUpkeepState.failed,TwoDeck.abstract,
    TwoDeck.phase,TwoDeck.loss,TwoDeck.player,TwoDeck.other,Foundation.other,active]

theorem abstract_drawn (g : Game) (pool : interaction.ManaPool)
    (lib hand : alloc.vec.Vec cards.Card) (c : cards.Card)
    (cards : hand.val = (activeSeat g).hand.val ++ [c]) :
    TwoDeck.abstract (drawn g pool lib hand) =
      InteractionUpkeepState.drawn (TwoDeck.abstract (base g pool)) (lib.val.map (·.val)) c.val := by
  cases active : g.active <;>
    simp [drawn,base,InteractionUpkeepState.drawn,TwoDeck.abstract,TwoDeck.seat,
      TwoDeck.atPlayer,TwoDeck.player,TwoDeck.phase,TwoDeck.priorityPoint,active,
      actorIndex,activeSeat,Array.set_val_eq]
  all_goals
    funext p
    cases p <;> simp_all [activeSeat,TwoDeck.atPlayer,TwoDeck.player]

theorem preserves {decks g r} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (live : g.outcome = none) (empty : g.stack.val = []) (effect : Effect g r) :
    TurnPreserve.Inv decks r := by
  obtain ⟨pool,zero,effect⟩ := effect
  have hv : TwoDeck.Valid decks (TwoDeck.abstract (base g pool)) := h.valid
  have hp : (TwoDeck.abstract (base g pool)).phase = .main1 := by simp [TwoDeck.abstract,base,TwoDeck.phase,phase]
  have hw : (TwoDeck.abstract (base g pool)).priorityPoint = some .upkeep := by simp [TwoDeck.abstract,base,TwoDeck.priorityPoint,point]
  have hl : (TwoDeck.abstract (base g pool)).outcome = none := by simp [TwoDeck.abstract,base,live]
  rcases effect with ⟨library,rfl⟩ | ⟨lib,hand,c,library,cards,rfl⟩
  · refine ⟨⟨?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩,?_,
      SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
    · rw [abstract_failed]
      apply InteractionUpkeepState.failed_valid hv hp hl
      simpa [TwoDeck.abstract,TwoDeck.seat,base,activeSeat] using congrArg (List.map UScalar.val) library
    · rw [abstract_failed]
      exact InteractionUpkeepState.failed_clock h.clock hp hw
    · rw [abstract_failed]
      exact InteractionUpkeepState.failed_draws h.draws hl hw
  · have library' : lib.val.map UScalar.val ++ [c.val] =
        ((TwoDeck.abstract (base g pool)).seats (TwoDeck.abstract (base g pool)).active).library := by
      simpa [TwoDeck.abstract,TwoDeck.seat,base,activeSeat] using congrArg (List.map UScalar.val) library
    have plain : DeploymentPlain.Plain (drawn g pool lib hand) := by
      constructor <;> intro i <;> fin_cases i <;> cases a : g.active <;>
        simp [drawn,base,activeSeat,actorIndex,TwoDeck.atPlayer,TwoDeck.player,a,Array.set_val_eq]
      all_goals first | exact h.plain.1 0 | exact h.plain.1 1 | exact fun p hp => Nat.eq_zero_of_le_zero (h.plain.2 0 p hp) | exact fun p hp => Nat.eq_zero_of_le_zero (h.plain.2 1 p hp)
    refine ⟨⟨?_,?_,?_,?_,h.triggers_empty,plain,h.legacy⟩,?_,?_⟩
    · rw [abstract_drawn g pool lib hand c cards]
      exact InteractionUpkeepState.drawn_valid hv hp (by simp [TwoDeck.abstract,base,empty]) hl _ _ library'
    · rw [abstract_drawn g pool lib hand c cards]
      exact InteractionUpkeepState.drawn_budget h.budget _ _
    · rw [abstract_drawn g pool lib hand c cards]
      exact InteractionUpkeepState.drawn_clock h.clock hp hw _ _
    · apply SpellTurnResources.boards g _ h.resources
      · intro i
        fin_cases i <;> cases a : g.active <;>
          simp [drawn,base,activeSeat,actorIndex,TwoDeck.atPlayer,TwoDeck.player,a,Array.set_val_eq]
      · cases a : g.active <;>
          simp [SpellResource.graveCredit,drawn,base,activeSeat,actorIndex,TwoDeck.atPlayer,TwoDeck.player,a,Array.set_val_eq]
    · rw [abstract_drawn g pool lib hand c cards]
      exact InteractionUpkeepState.drawn_draws h.draws hl hw _ _ library'
    · apply SpellBoardTypes.cards g _ h.permanents
      intro i
      fin_cases i <;> cases a : g.active <;>
        simp [drawn,base,activeSeat,actorIndex,TwoDeck.atPlayer,TwoDeck.player,a,Array.set_val_eq]

@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (live : g.outcome = none) (later : g.turn ≠ 1#u16)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ∧ Effect g r.2 ⦄ := by
  apply WP.spec_mono (upkeep h.toInv phase point live later passed empty)
  intro r hr
  exact ⟨hr.1,preserves h phase point live empty hr.2,hr.2⟩

def entered (g : Game) (pool : interaction.ManaPool) : Game :=
  {base g pool with
    phase := .Main1, actor := g.active, priority_point := none,
    priority := ⟨g.active,g.active,false⟩}

@[step] theorem enter_main {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Main1)
    (point : (g.priority_point = some .Upkeep ∧ g.turn = 1#u16) ∨ g.priority_point = some .Draw)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r.2 = entered g pool ⦄ := by
  have priority : InteractionInvariant.HasPriority g := Or.inr (Or.inl phase)
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances g actions (fun r => TurnPreserve.Inv decks r ∧
    ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r = entered g pool) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.1.triggers_empty)
  intro pool zero
  have result : Game.advance_priority_window {g with
      actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active,passed := false}} =
      .ok (entered g pool) := by
    rcases point with ⟨point,turn⟩ | point <;>
      simp [Game.advance_priority_window, *,entered,base,InteractionEndCombat.active h.toInv]
  rw [result,WP.spec_ok]
  refine ⟨?_,pool,zero,rfl⟩
  have abstract : TwoDeck.abstract (entered g pool) =
      InteractionUpkeepState.entered (TwoDeck.abstract (base g pool)) := rfl
  have hp : (TwoDeck.abstract (base g pool)).phase = .main1 := by simp [TwoDeck.abstract,base,TwoDeck.phase,phase]
  have hl : (TwoDeck.abstract (base g pool)).outcome = none := by simp [TwoDeck.abstract,base,live]
  have hw : ((TwoDeck.abstract (base g pool)).priorityPoint = some .upkeep ∧
      (TwoDeck.abstract (base g pool)).turn = 1) ∨ (TwoDeck.abstract (base g pool)).priorityPoint = some .draw := by
    rcases point with ⟨point,turn⟩ | point <;>
      simp [TwoDeck.abstract,base,TwoDeck.priorityPoint, *]
  refine ⟨⟨?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩,?_,
      SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  · rw [abstract]
    exact InteractionUpkeepState.entered_valid h.valid hp hl
  · rw [abstract]
    exact InteractionUpkeepState.entered_clock h.clock hp (hw.imp And.left id)
  · rw [abstract]
    exact InteractionUpkeepState.entered_draws h.valid h.draws hl hw

end InteractionUpkeep
