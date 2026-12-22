import ActivatedDrawClock
import SpellPostFacts

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedLibraryFrames

structure Retained (g r : Game) : Prop where
  turn : r.turn = g.turn
  point : r.priority_point = g.priority_point
  library : ∀ i : Fin 2, r.seats.val[i.val].library.length ≤ g.seats.val[i.val].library.length

theorem clock (g r : Game) (bounded : ActivatedDrawClock.Bounded g) (live : g.outcome = none)
    (frame : Retained g r) : ActivatedDrawClock.Bounded r := by
  apply ActivatedDrawClock.retained g r bounded live frame.turn frame.point
  have one := frame.library 0
  have two := frame.library 1
  change r.seats.val[0].library.length ≤ g.seats.val[0].library.length at one
  change r.seats.val[1].library.length ≤ g.seats.val[1].library.length at two
  simp only [ActivatedDrawClock.libraries]
  omega

theorem trans (g middle r : Game) (one : Retained g middle) (two : Retained middle r) : Retained g r :=
  ⟨two.turn.trans one.turn,two.point.trans one.point,fun i => le_trans (two.library i) (one.library i)⟩

theorem unchanged (g : Game) : Retained g g := ⟨rfl,rfl,fun _ => le_refl _⟩

theorem damage (g r : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount r) : Retained g r := by
  have frame := (SpellConservation.damage g r target amount effect).1
  refine ⟨by rw [frame],by rw [frame],?_⟩
  cases target with
  | Player p =>
    obtain ⟨life,_,rfl⟩ := effect
    intro i
    fin_cases i <;> cases p <;> simp [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
  | Creature id =>
    simp only [SpellDamage.Effect] at effect
    split_ifs at effect
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      intro i
      fin_cases i <;> simp [Array.set_val_eq,h0.2.2.1,h1.2.2.1]
    · subst r; exact fun _ => le_refl _

theorem selected (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (shape : ActivatedRegistry.SelectedProgram program)
    (execution : SpellProgram.Executed g after spell program first second failed) : Retained g after := by
  unfold SpellProgram.Executed at execution
  split_ifs at execution
  · obtain ⟨middle,failedHead,head,tail⟩ := execution
    simp only [shape.1] at tail
    rw [tail.1]
    rcases shape.2 with damage | draw
    · rw [damage.2] at head
      change failedHead = false ∧ _ at head
      have effect := head.2
      cases choice : SpellInstruction.selected spell .First first second with
      | none =>
        simp only [choice] at effect
        rw [effect]; exact unchanged g
      | some target =>
        simp only [choice] at effect
        exact ActivatedLibraryFrames.damage g middle target 1#u16 effect
    · rw [draw.2] at head
      obtain ⟨s,hs,rfl⟩ := head
      refine ⟨rfl,rfl,?_⟩
      have remaining := hs.1
      intro i
      fin_cases i <;> cases controller : spell.controller <;>
        simp [OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,controller,remaining]
  · rw [execution.1]; exact unchanged g

theorem program (g after : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool) (registered : spell.card.val < 52)
    (definition : (Mana.facts spell.card).ability = .Spell p)
    (execution : SpellProgram.Executed g after spell p first second failed) : Retained g after := by
  have facts := SpellProgramFacts.executed g after spell p first second failed registered definition execution
  exact ⟨by rw [facts.frame],by rw [facts.frame],facts.library⟩

theorem post (g r : Game) (spell : StackSpell) (effect : SpellPost.Post g spell r) : Retained g r := by
  have facts := SpellPostFacts.post g r spell effect
  exact ⟨by rw [facts.frame],by rw [facts.frame],fun i => by rw [facts.library i]⟩

theorem ability_post (g r : Game) (effect : ActivatedPost.Post g r) : Retained g r := by
  obtain ⟨s0,s1,h0,h1,frame,_⟩ := effect
  rw [frame]
  refine ⟨rfl,rfl,?_⟩
  intro i
  fin_cases i <;> simp [ActivatedPost.cleared,Array.set_val_eq,h0.2.2.1,h1.2.2.1]

theorem finish (g : Game) (controller : Player) (failed : Bool) :
    Retained g (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨rfl,rfl,fun _ => le_refl _⟩

theorem legacy_effects (g r : Game) (targets : Targets) (first second : U16)
    (effect : InteractionEffects.Effects g targets first second r) : Retained g r := by
  have frame := InteractionEffects.effects_frame g r targets first second effect
  refine ⟨by rw [frame.1],by rw [frame.1],?_⟩
  intro i
  have library := (frame.2 i).2.1
  change r.seats.val[i.val].library = g.seats.val[i.val].library at library
  rw [library]

theorem legacy_post (g r : Game) (spell : StackSpell) (effect : InteractionResolutionState.Post g spell r) : Retained g r := by
  obtain ⟨grave,s0,s1,_,h0,h1,frame,_⟩ := effect
  rw [frame]
  refine ⟨rfl,rfl,?_⟩
  intro i
  fin_cases i <;> cases controller : spell.controller <;>
    simp [InteractionResolutionState.cleared,InteractionResolutionState.seated,
      OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller,h0.2.2.1,h1.2.2.1]

theorem legacy_finish (g : Game) : Retained g (InteractionDamageResolution.finish g) := by
  simp only [InteractionDamageResolution.finish]
  split_ifs <;> exact ⟨rfl,rfl,fun _ => le_refl _⟩

#print axioms clock
#print axioms selected
#print axioms program
#print axioms post
#print axioms ability_post
end ActivatedLibraryFrames
