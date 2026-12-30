import ManaViewState

open Aeneas Aeneas.Std mtg_engine
namespace ManaView
open ManaObservation

/-- Erasing a basic land's tap flag does not change any supported creature
    target filter. Creature tap flags and temporary characteristics are kept. -/
@[simp] theorem allowed_project (filter : spells.TargetFilter) (p : Permanent) :
    SpellTargets.allowed filter (permanent p) = SpellTargets.allowed filter p := by
  by_cases land : ManaGame.land p = true
  · have physical : p.token = none := (by simpa [ManaGame.land,or_assoc] using land : p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)).1
    have cards : p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37 := by
      exact (by simpa [ManaGame.land,or_assoc] using land : p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)).2
    rcases cards with card | card | card | card <;>
      simp [permanent,land,SpellTargets.allowed,SpellTargets.permanentLand,physical,SpellTargets.land,Mana.facts,Mana.catalog,cards.CATALOG,card]
  · simp [permanent,land]

theorem target_legal_equal {g h} (e : Same g h) (filter : spells.TargetFilter) (target : Target) :
    SpellTargets.legal g filter target = SpellTargets.legal h filter target := by
  cases target with
  | Player p => rfl
  | Creature id =>
    have zero := lookup_equal e .One id
    have one := lookup_equal e .Two id
    change (g.seats.val[0].board.val.find? (fun p => p.id == id)).map permanent =
      (h.seats.val[0].board.val.find? (fun p => p.id == id)).map permanent at zero
    change (g.seats.val[1].board.val.find? (fun p => p.id == id)).map permanent =
      (h.seats.val[1].board.val.find? (fun p => p.id == id)).map permanent at one
    have both : (SpellTargets.found g id).map permanent = (SpellTargets.found h id).map permanent := by
      unfold SpellTargets.found
      change ((g.seats.val[0].board.val.find? _).orElse (fun _ => g.seats.val[1].board.val.find? _)).map permanent =
        ((h.seats.val[0].board.val.find? _).orElse (fun _ => h.seats.val[1].board.val.find? _)).map permanent
      have distribute (a b : Option Permanent) :
          (a.orElse (fun _ => b)).map permanent =
            (a.map permanent).orElse (fun _ => b.map permanent) := by
        cases a <;> rfl
      rw [distribute,distribute,zero,one]
    have flags := congrArg (Option.any (SpellTargets.allowed filter)) both
    simpa only [SpellTargets.legal,Option.any_map,Function.comp_def,allowed_project] using flags

theorem target_choices_equal {g h} (e : Same g h) (choices : spells.TargetChoices) (targets : Targets) :
    SpellTargets.choicesLegal g choices targets = SpellTargets.choicesLegal h choices targets := by
  cases choices <;> cases targets <;> simp only [SpellTargets.choicesLegal,target_legal_equal e]

end ManaView
