import ActivatedResolveEffect

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedBoundaryEffect
open ActivatedGlobal ActivatedWindowFrames

def opened (g : Game) (point : PriorityPoint) : Game :=
  {g with actor := g.active,priority_point := some point,priority := ⟨g.active,g.active,false⟩}

/-- Exact empty-stack boundary effects, after both mana pools are cleared. -/
def Effect (g r : Game) : Prop :=
  match g.priority_point with
  | none => if g.phase = .Main1 then r = opened {g with phase := .Attack} .BeginningCombat
      else r = opened g .EndStep
  | some .Upkeep => if g.turn = 1#u16 then r = {g with phase := .Main1,priority_point := none}
      else ∃ drawn, TurnDraw.Effect {g with priority_point := none} drawn ∧
        r = if drawn.outcome.isNone then opened drawn .Draw else drawn
  | some .Draw => r = {g with phase := .Main1,priority_point := none}
  | some .BeginningCombat => r = {g with phase := .Attack,priority_point := none}
  | some .AfterAttackers => if g.combat.val = [] then r = opened g .EndCombat
      else r = {g with actor := Foundation.other g.active,phase := .Block,priority_point := none}
  | some .AfterBlockers => ∃ started,
      started.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly (ActivatedDamageEntry.entering g)) ∧
      started = {ActivatedDamageEntry.entering g with early_participants := started.early_participants, first_damage_step := !started.early_participants.val.isEmpty} ∧
      InteractionCombatAdvance.Transition started r
  | some .AfterFirstDamage => InteractionCombatAdvance.Transition {g with priority_point := none} r
  | some .AfterDamage => r = opened g .EndCombat
  | some .EndCombat => r = {g with actor := g.active,phase := .Main2,priority_point := none, combat := alloc.vec.Vec.new Combat,first_damage_step := false,early_participants := alloc.vec.Vec.new U8}
  | some .EndStep => InteractionCleanup.Effect {g with phase := .Cleanup,priority_point := none} r

@[step] theorem advances (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (empty : g.stack.val = []) (pool : interaction.ManaPool)
    (zero : InteractionMana.amounts pool = List.replicate 6 0) :
    Game.advance_priority_window (cleared g pool) ⦃ r => Effect (cleared g pool) r ⦄ := by
  have domain := response decks g h (Or.inr priority)
  have core := h.state.live.combat.turn.state.core
  have compatible := h.flow.compatible.window
  have ready := ActivatedDamagePass.cleared_domain (playerDecks decks) g domain live empty pool zero
  cases point : g.priority_point with
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    rcases phase with phase | phase
    · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
      simp [Effect,opened,cleared,point,phase]
    · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
      simp [Effect,opened,cleared,point,phase]
  | some window =>
    cases window <;> simp only [InteractionControl.Window,point] at compatible
    case Upkeep =>
      by_cases first : g.turn = 1#u16
      · rw [InteractionBoundaries.first_upkeep (cleared g pool) point first,WP.spec_ok]
        simp [Effect,cleared,point,first]
      · let before := {cleared g pool with priority_point := none}
        simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
        change (do let drawn ← Game.draw_for_turn before
                   if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
          ⦃ r => _ ⦄
        have total := ActivatedInventory.seat_total (playerDecks decks) g core.structural.inventory g.active
        have hand : (InteractionDraw.activeSeat before).hand.length ≤ 40 := by
          change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.length ≤ 40
          omega
        have library : (InteractionDraw.activeSeat before).library.length ≤ 40 := by
          change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.length ≤ 40
          omega
        step with TurnDraw.draws before hand library as ⟨drawn,effect⟩
        simp only [Effect,cleared,point,first,↓reduceIte]
        split
        · rename_i alive
          simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
          exact ⟨drawn,effect,by simp [alive,opened]⟩
        · rename_i dead
          simp only [WP.spec_ok]
          exact ⟨drawn,effect,by simp [dead]⟩
    case Draw =>
      rw [InteractionBoundaries.draw (cleared g pool) point,WP.spec_ok]
      simp [Effect,cleared,point]
    case BeginningCombat =>
      rw [InteractionBoundaries.beginning_combat (cleared g pool) point,WP.spec_ok]
      simp [Effect,cleared,point]
    case AfterAttackers =>
      by_cases combat : g.combat.val = []
      · rw [InteractionBoundaries.no_attackers (cleared g pool) point (by simp [cleared,alloc.vec.Vec.length,combat]),WP.spec_ok]
        simp [Effect,cleared,point,combat,opened]
      · rw [InteractionBoundaries.blockers (cleared g pool) point (by simpa [cleared,alloc.vec.Vec.length] using combat),WP.spec_ok]
        simp [Effect,cleared,point,combat]
    case AfterBlockers =>
      let before := ActivatedDamageEntry.entering (cleared g pool)
      simp only [Game.advance_priority_window,cleared,point]
      change (do let started ← Game.begin_damage before; Game.advance_damage started) ⦃ r => _ ⦄
      have begins := AdvancedBegin.begin_damage before ready.state.live.combat.turn.state.geometry.combat
        (ActivatedAttack.board_bound (playerDecks decks) g core.structural.inventory)
        (InteractionIdentity.board_unique g core.structural.identities)
        (ActivatedAttack.board_cards (playerDecks decks) g core.structural.inventory core.structural.legacy)
        ready.state.live.combat.turn.state.geometry.blockers
      step with WP.spec_and
        (ActivatedDamageStart.begins (playerDecks decks) (cleared g pool) ready live compatible point empty (cleared_pools g pool zero))
        begins as ⟨started,state,alive,damage,noPoint,snapshot,early,exact⟩
      apply WP.spec_mono (ActivatedAdvanceDamage.advance (playerDecks decks) started state.state alive
        (ActivatedAllocations.bounds started state.zero) damage noPoint snapshot)
      intro r result
      simp only [Effect,cleared,point]
      exact ⟨started,early,exact,result.1⟩
    case AfterFirstDamage =>
      have before := ActivatedDamagePass.after_first_domain (playerDecks decks) (cleared g pool) ready live compatible.1 point empty (cleared_pools g pool zero)
      rw [InteractionBoundaries.after_first_damage (cleared g pool) point]
      apply WP.spec_mono (ActivatedAdvanceDamage.advance (playerDecks decks) {cleared g pool with priority_point := none}
        before.state live (ActivatedAllocations.bounds _ before.zero) compatible.1 rfl h.flow.snapshot)
      intro r result
      simpa only [Effect,cleared,point] using result.1
    case AfterDamage =>
      rw [InteractionBoundaries.after_damage (cleared g pool) point,WP.spec_ok]
      simp [Effect,cleared,point,opened]
    case EndCombat =>
      rw [InteractionBoundaries.end_combat (cleared g pool) point]
      simp [Game.finish_combat,Effect,cleared,point]
    case EndStep =>
      rw [InteractionBoundaries.end_step (cleared g pool) point]
      have turn := ActivatedDrawClock.turn_bound g h.state.live.combat.turn.clock live
      apply WP.spec_mono (InteractionCleanup.cleanup {cleared g pool with phase := .Cleanup,priority_point := none}
        (ActivatedAttack.board_bound (playerDecks decks) g core.structural.inventory)
        (by change g.turn.val < 65535; omega))
      intro r result
      simpa only [Effect,cleared,point] using result

#print axioms advances
end ActivatedBoundaryEffect
