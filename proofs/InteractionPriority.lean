import generated.MtgEngine

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPriority

-- Component refinement of the runtime priority protocol. These results alone
-- are not an initialized whole-game stack theorem.
def other : Player → Player
  | .One => .Two
  | .Two => .One

def same : Player → Player → Bool
  | .One, .One | .Two, .Two => true
  | _, _ => false

def pass (w : interaction.PriorityWindow) (p : Player) (empty : Bool) :
    Option interaction.PassResult × interaction.PriorityWindow :=
  if same p w.holder then
    if w.passed then
      (some (if empty then .Advance else .Resolve),
        { w with holder := w.active, passed := false })
    else (some .Waiting, { w with holder := other w.holder, passed := true })
  else (none, w)

@[simp] theorem player_eq (a b : Player) :
    Player.Insts.CoreCmpPartialEqPlayer.eq a b = .ok (same a b) := by
  cases a <;> cases b <;>
    simp [Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant, same]

@[simp] theorem player_ne (a b : Player) :
    core.cmp.PartialEq.ne.trait_default Player.Insts.CoreCmpPartialEqPlayer a b =
      .ok (!(same a b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    player_eq]

@[simp] theorem other_refines (p : Player) : Player.other p = .ok (other p) := by
  cases p <;> simp [Player.other, same, other]

@[simp] theorem new_refines (p : Player) :
    interaction.PriorityWindow.new p = .ok ⟨p,p,false⟩ := rfl

@[simp] theorem holder_refines (w : interaction.PriorityWindow) :
    interaction.PriorityWindow.impl.holder w = .ok w.holder := rfl

@[simp] theorem acted_refines (w : interaction.PriorityWindow) (p : Player) :
    interaction.PriorityWindow.acted w p =
      .ok (if same p w.holder then (true, { w with passed := false }) else (false,w)) := by
  simp only [interaction.PriorityWindow.acted, player_ne, bind_ok]
  cases same p w.holder <;> rfl

@[simp] theorem pass_refines (w : interaction.PriorityWindow) (p : Player) (empty : Bool) :
    interaction.PriorityWindow.pass w p empty = .ok (pass w p empty) := by
  simp only [interaction.PriorityWindow.pass, player_ne, bind_ok, pass]
  cases same p w.holder <;> cases w.passed <;> cases empty <;> simp

theorem rejected_pass_unchanged (w : interaction.PriorityWindow) (p : Player)
    (empty : Bool) (h : same p w.holder = false) :
    interaction.PriorityWindow.pass w p empty = .ok (none,w) := by
  simp [pass,h]

theorem rejected_action_unchanged (w : interaction.PriorityWindow) (p : Player)
    (h : same p w.holder = false) :
    interaction.PriorityWindow.acted w p = .ok (false,w) := by simp [h]

/-- The actual extracted calls require two successive passes. A nonempty
stack resolves one object; an empty stack advances. Either resets the holder. -/
theorem two_passes (active holder : Player) (empty : Bool) :
    (do let (_, w) ← interaction.PriorityWindow.pass ⟨active,holder,false⟩ holder empty
        interaction.PriorityWindow.pass w (other holder) empty) =
      .ok (some (if empty then interaction.PassResult.Advance else .Resolve),
        (⟨active,active,false⟩ : interaction.PriorityWindow)) := by
  cases holder <;> cases empty <;> simp [pass,same,other]

/-- Any successful action interrupts the pass sequence, including an immediate
mana ability. Casting/activation retains the current holder, even when inactive. -/
theorem action_interrupts (active holder : Player) (passed empty : Bool) :
    (do let (_, w) ← interaction.PriorityWindow.acted ⟨active,holder,passed⟩ holder
        interaction.PriorityWindow.pass w holder empty) =
      .ok (some interaction.PassResult.Waiting,
        (⟨active,other holder,true⟩ : interaction.PriorityWindow)) := by
  cases holder <;> simp [pass,same]

def main : Phase → Bool
  | .Main1 | .Main2 => true
  | _ => false

@[simp] theorem timing_refines (w : interaction.PriorityWindow) (p : Player)
    (phase : Phase) (empty : Bool) :
    interaction.PriorityWindow.sorcery_timing w p phase empty =
      .ok (same p w.holder && same p w.active && empty && main phase) := by
  simp only [interaction.PriorityWindow.sorcery_timing, player_eq, bind_ok]
  cases same p w.holder <;> cases same p w.active <;> cases empty <;> cases phase <;>
    simp [Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant, main]

/-- Runtime window entry initializes holder and pass history from the active
player. It preserves all zones, life totals, mana and the stack. -/
@[simp] theorem open_window_refines (g : Game) (point : PriorityPoint) :
    Game.open_priority g point = .ok
      { g with actor := g.active, priority_point := some point, priority := ⟨g.active, g.active, false⟩ } := by
  simp [Game.open_priority, interaction.PriorityWindow.new]

/-- Closing the beginning-of-combat window enables the turn-based declaration;
no card, mana, combat assignment or player information is changed here. -/
theorem beginning_combat_boundary (g : Game) :
    Game.advance_priority_window { g with priority_point := some .BeginningCombat } =
      .ok { g with phase := .Attack, priority_point := none } := by
  simp [Game.advance_priority_window]

theorem draw_boundary (g : Game) :
    Game.advance_priority_window { g with priority_point := some .Draw } =
      .ok { g with phase := .Main1, priority_point := none } := by
  simp [Game.advance_priority_window]

/-- After damage resolves, a distinct end-of-combat window still occurs. -/
theorem after_damage_boundary (g : Game) :
    Game.advance_priority_window { g with priority_point := some .AfterDamage } =
      .ok { g with actor := g.active, priority_point := some .EndCombat, priority := ⟨g.active, g.active, false⟩ } := by
  simp [Game.advance_priority_window]

/-- In a two-player game the starting player skips the first draw step. -/
theorem first_upkeep_skips_draw (g : Game) (h : g.turn = 1#u16) :
    Game.advance_priority_window { g with priority_point := some .Upkeep } =
      .ok { g with phase := .Main1, priority_point := none } := by
  simp [Game.advance_priority_window, h]

@[simp] theorem clone_spell (spell : StackSpell) :
    StackSpell.Insts.CoreCloneClone.clone spell = .ok spell := by
  rcases spell with ⟨ability, targets, card, controller⟩
  cases ability <;>
    simp [StackSpell.Insts.CoreCloneClone.clone, cards.Card.Insts.CoreCloneClone.clone,
      Player.Insts.CoreCloneClone.clone, Targets.Insts.CoreCloneClone.clone,
      core.option.Option.Insts.CoreCloneClone.clone, core.clone.CloneTuple2,
      core.clone.CloneTuple2.clone, spells.Program.Insts.CoreCloneClone,
      spells.Program.Insts.CoreCloneClone.clone, core.clone.CloneU8,
      core.clone.impls.CloneU8.clone, lift]

/-- Popping an empty runtime stack returns no object and leaves it unchanged. -/
theorem stack_pop_empty (stack : alloc.vec.Vec StackSpell) (h : stack.val = []) :
    pop_spell stack = .ok (none, stack) := by
  simp [pop_spell, alloc.vec.Vec.is_empty, h]

/-- Actual Rust stack removal returns exactly the last object, preserving the
ordered prefix. No successful-pop premise or game-rule axiom is assumed. -/
@[step] theorem stack_pop_last (stack : alloc.vec.Vec StackSpell)
    (hpos : 0 < stack.length) :
    pop_spell stack ⦃ r => ∃ spell, r.1 = some spell ∧ r.2.val ++ [spell] = stack.val ⦄ := by
  unfold pop_spell
  step
  have hn : stack.length ≠ 0 := by omega
  simp only [b_post, hn, ↓reduceIte]
  step as ⟨last, hl⟩
  step as ⟨spell, hs⟩
  simp only [clone_spell, bind_ok]
  step as ⟨remaining, hr⟩
  · exact clone_spell spell
  refine ⟨spell, rfl, ?_⟩
  have he : last.val + 1 = stack.val.length := by scalar_tac
  have hlt : last.val < stack.val.length := by scalar_tac
  rw [hr]
  simp only [List.resize, Nat.sub_eq_zero_of_le (by omega : last.val ≤ stack.val.length), List.replicate_zero, List.append_nil]
  rw [hs]
  simpa [he] using List.take_append_getElem stack.val last.val hlt

/-- Total stack-pop refinement: empty rejection or exact LIFO removal. -/
theorem stack_pop_refines (stack : alloc.vec.Vec StackSpell) :
    pop_spell stack ⦃ r =>
      if stack.val = [] then r = (none, stack)
      else ∃ spell, r.1 = some spell ∧ r.2.val ++ [spell] = stack.val ⦄ := by
  by_cases h : stack.val = []
  · rw [stack_pop_empty stack h]
    simp [h]
  · have hpos : 0 < stack.length := by
      change 0 < stack.val.length
      exact List.length_pos_iff.mpr h
    apply WP.spec_mono (stack_pop_last stack hpos)
    intro r hr
    simpa [h] using hr

end InteractionPriority
