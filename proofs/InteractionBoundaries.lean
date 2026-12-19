import InteractionPass

open Aeneas Aeneas.Std mtg_engine

namespace InteractionBoundaries

/-- Main one closes into a separate beginning-combat priority window. -/
theorem main_one (g : Game) (hp : g.priority_point = none) (hf : g.phase = .Main1) :
    Game.advance_priority_window g = .ok
      {g with phase := .Attack, actor := g.active, priority_point := some .BeginningCombat, priority := ⟨g.active, g.active, false⟩} := by
  simp [Game.advance_priority_window, hp, hf, Phase.Insts.CoreCmpPartialEqPhase.eq,
    Phase.read_discriminant]

/-- Main two closes into end-step priority, before cleanup. -/
theorem main_two (g : Game) (hp : g.priority_point = none) (hf : g.phase = .Main2) :
    Game.advance_priority_window g = .ok
      {g with actor := g.active, priority_point := some .EndStep, priority := ⟨g.active, g.active, false⟩} := by
  simp [Game.advance_priority_window, hp, hf, Phase.Insts.CoreCmpPartialEqPhase.eq,
    Phase.read_discriminant]

/-- No attackers still produces end-combat priority. -/
theorem no_attackers (g : Game) (hp : g.priority_point = some .AfterAttackers)
    (hc : g.combat.length = 0) :
    Game.advance_priority_window g = .ok
      {g with actor := g.active, priority_point := some .EndCombat, priority := ⟨g.active, g.active, false⟩} := by
  simp [Game.advance_priority_window, hp, alloc.vec.Vec.is_empty, hc]

/-- Blocker declarations belong to the nonactive player, outside priority. -/
theorem blockers (g : Game) (hp : g.priority_point = some .AfterAttackers)
    (hc : g.combat.length ≠ 0) :
    Game.advance_priority_window g = .ok
      {g with actor := Foundation.other g.active, phase := .Block, priority_point := none} := by
  simp [Game.advance_priority_window, hp, alloc.vec.Vec.is_empty, hc,
    InteractionPriority.other]
  cases g.active <;> rfl

/-- The upkeep boundary draws before granting draw-step priority, and grants
    no priority if that draw terminates the game. -/
theorem upkeep (g drawn : Game) (hp : g.priority_point = some .Upkeep)
    (ht : g.turn ≠ 1#u16)
    (hd : Game.draw_for_turn {g with priority_point := none} = .ok drawn) :
    Game.advance_priority_window g = .ok
      (if drawn.outcome.isNone then
        {drawn with actor := drawn.active, priority_point := some .Draw, priority := ⟨drawn.active, drawn.active, false⟩}
       else drawn) := by
  simp [Game.advance_priority_window, hp, ht, hd, core.option.Option.is_none]
  cases drawn.outcome <;> simp

/-- The first turn skips its draw and enters the first main phase. -/
theorem first_upkeep (g : Game) (hp : g.priority_point = some .Upkeep)
    (ht : g.turn = 1#u16) :
    Game.advance_priority_window g = .ok {g with phase := .Main1, priority_point := none} := by
  simp [Game.advance_priority_window, hp, ht]

theorem draw (g : Game) (hp : g.priority_point = some .Draw) :
    Game.advance_priority_window g = .ok {g with phase := .Main1, priority_point := none} := by
  simp [Game.advance_priority_window, hp]

theorem beginning_combat (g : Game) (hp : g.priority_point = some .BeginningCombat) :
    Game.advance_priority_window g = .ok {g with phase := .Attack, priority_point := none} := by
  simp [Game.advance_priority_window, hp]

theorem after_damage (g : Game) (hp : g.priority_point = some .AfterDamage) :
    Game.advance_priority_window g = .ok
      {g with actor := g.active, priority_point := some .EndCombat, priority := ⟨g.active, g.active, false⟩} := by
  simp [Game.advance_priority_window, hp]

/-- Damage and cleanup calls remain explicit obligations, rather than being
    hidden behind a claim that the boundary itself proves those transitions. -/
theorem after_blockers (g begun : Game) (hp : g.priority_point = some .AfterBlockers)
    (hb : Game.begin_damage {g with phase := .Damage, priority_point := none} = .ok begun) :
    Game.advance_priority_window g = Game.advance_damage begun := by
  simp [Game.advance_priority_window, hp, hb]

theorem after_first_damage (g : Game) (hp : g.priority_point = some .AfterFirstDamage) :
    Game.advance_priority_window g = Game.advance_damage {g with priority_point := none} := by
  simp [Game.advance_priority_window, hp]

theorem end_combat (g : Game) (hp : g.priority_point = some .EndCombat) :
    Game.advance_priority_window g = Game.finish_combat {g with priority_point := none} := by
  simp [Game.advance_priority_window, hp]

theorem end_step (g : Game) (hp : g.priority_point = some .EndStep) :
    Game.advance_priority_window g = Game.cleanup {g with phase := .Cleanup, priority_point := none} := by
  simp [Game.advance_priority_window, hp]

end InteractionBoundaries
