import ActivatedLifeClock

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedLifeFrames

def shape (g : Game) := (g.turn,g.priority_point,g.phase,g.first_damage_step,g.early_participants)

structure Retained (g r : Game) : Prop where
  shape : shape r = shape g
  life : ∀ i : Fin 2, r.seats.val[i.val].life.val ≤ g.seats.val[i.val].life.val

theorem clock (g r : Game) (bounded : ActivatedLifeClock.Bounded g) (live : g.outcome = none)
    (frame : Retained g r) : ActivatedLifeClock.Bounded r := by
  have fields := frame.shape
  simp only [shape,Prod.mk.injEq] at fields
  exact ActivatedLifeClock.retained g r bounded live fields.1 fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2 frame.life

theorem unchanged (g : Game) : Retained g g := ⟨rfl,fun _ => le_refl _⟩

theorem trans (g middle r : Game) (one : Retained g middle) (two : Retained middle r) : Retained g r :=
  ⟨two.shape.trans one.shape,fun i => le_trans (two.life i) (one.life i)⟩

theorem damage (g r : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount r) : Retained g r := by
  have frame := (SpellConservation.damage g r target amount effect).1
  refine ⟨by rw [frame]; rfl,?_⟩
  cases target with
  | Player p =>
    obtain ⟨life,hl,rfl⟩ := effect
    intro i
    fin_cases i <;> cases p <;>
      simp [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] at hl ⊢
    all_goals omega
  | Creature id =>
    simp only [SpellDamage.Effect] at effect
    split_ifs at effect
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      intro i
      fin_cases i <;> simp [Array.set_val_eq,h0.1,h1.1]
    · subst r; exact fun _ => le_refl _

theorem selected (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (selected : ActivatedRegistry.SelectedProgram program)
    (execution : SpellProgram.Executed g after spell program first second failed) : Retained g after := by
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
        rw [effect]; exact unchanged g
      | some target =>
        simp only [choice] at effect
        exact ActivatedLifeFrames.damage g middle target 1#u16 effect
    · rw [draw.2] at head
      obtain ⟨s,hs,rfl⟩ := head
      refine ⟨rfl,?_⟩
      have life := hs.2.2.2.1
      intro i
      fin_cases i <;> cases controller : spell.controller <;>
        simp [OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,controller,life]
  · rw [execution.1]; exact unchanged g

theorem program (g after : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool) (registered : spell.card.val < 52)
    (definition : (Mana.facts spell.card).ability = .Spell p)
    (execution : SpellProgram.Executed g after spell p first second failed) : Retained g after := by
  have facts := SpellProgramFacts.executed g after spell p first second failed registered definition execution
  exact ⟨by rw [facts.frame]; rfl,fun i => by rw [facts.life i]⟩

theorem post (g r : Game) (spell : StackSpell) (effect : SpellPost.Post g spell r) : Retained g r := by
  have facts := SpellPostFacts.post g r spell effect
  exact ⟨by rw [facts.frame]; rfl,fun i => by rw [facts.life i]⟩

theorem ability_post (g r : Game) (effect : ActivatedPost.Post g r) : Retained g r := by
  obtain ⟨s0,s1,h0,h1,frame,_⟩ := effect
  rw [frame]
  refine ⟨rfl,?_⟩
  intro i
  fin_cases i <;> simp [ActivatedPost.cleared,Array.set_val_eq,h0.1,h1.1]

theorem finish (g : Game) (controller : Player) (failed : Bool) :
    Retained g (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨rfl,fun _ => le_refl _⟩

theorem legacy_target (g r : Game) (target : Target) (amount : U16)
    (effect : InteractionCreatureTargets.Effect g target amount r) : Retained g r := by
  have frame := (InteractionEffects.effect_frame g r target amount effect).1
  refine ⟨by rw [frame]; rfl,?_⟩
  cases target with
  | Player p =>
    obtain ⟨life,hl,rfl⟩ := effect
    intro i
    fin_cases i <;> cases p <;>
      simp [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] at hl ⊢
    all_goals omega
  | Creature id =>
    simp only [InteractionCreatureTargets.Effect] at effect
    split_ifs at effect
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      intro i
      fin_cases i <;> simp [Array.set_val_eq,h0.1,h1.1]
    · subst r; exact fun _ => le_refl _

theorem legacy_effects (g r : Game) (targets : Targets) (first second : U16)
    (effect : InteractionEffects.Effects g targets first second r) : Retained g r := by
  cases targets with
  | None => subst r; exact unchanged g
  | One a => exact legacy_target g r a first effect
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact trans g middle r (legacy_target g middle a first one) (legacy_target middle r b second two)

theorem legacy_post (g r : Game) (spell : StackSpell) (effect : InteractionResolutionState.Post g spell r) : Retained g r := by
  obtain ⟨grave,s0,s1,_,h0,h1,frame,_⟩ := effect
  rw [frame]
  refine ⟨rfl,?_⟩
  intro i
  fin_cases i <;> cases controller : spell.controller <;>
    simp [InteractionResolutionState.cleared,InteractionResolutionState.seated,
      OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller,h0.1,h1.1]

theorem legacy_finish (g : Game) : Retained g (InteractionDamageResolution.finish g) := by
  simp only [InteractionDamageResolution.finish]
  split_ifs <;> exact ⟨rfl,fun _ => le_refl _⟩

#print axioms clock
#print axioms selected
#print axioms program
#print axioms post
#print axioms ability_post
#print axioms legacy_effects
#print axioms legacy_post
end ActivatedLifeFrames
