import SharedPostProgress
import SharedPotentialResolution

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageProgress
open SharedProgressRank
noncomputable section

theorem damage (g r : Game) (target : Target) (amount : U16)
    (h : SpellDamage.Effect g target amount r) : priority r ≤ priority g := by
  have tokens := SharedCreditsUnchanged.damage g r target amount h
  have events := SharedEventFrames.damage g r target amount h
  have frame := (SpellConservation.damage g r target amount h).1
  have bound := SharedResolutionMeasure.effects g r tokens.allocation events
    (by rw [frame]) (by rw [frame]) (by rw [frame])
    (SharedPotentialResolution.damage g r target amount h)
  rw [tokens.identity] at bound
  omega

theorem effects (g r : Game) (targets : Targets) (first second : U16)
    (h : SharedDamageBudget.Effects g targets first second r) : priority r ≤ priority g := by
  cases targets with
  | None => subst r; rfl
  | One target => exact damage g r target first h
  | Two a b =>
    obtain ⟨middle,one,two⟩ := h
    exact (damage middle r b second two).trans (damage g middle a first one)

#print axioms damage
#print axioms effects
end
end SharedDamageProgress
