import SharedActionFilter
import SharedHandCastMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedMenuSafety
open InteractionActivation SharedHandCastMenu SharedCardCastMenu

/-- Each action produced for a hand card retains that card's checked index. -/
theorem card (g : Game) (ability : registry.Ability) (hand : Usize) (targets : List Target)
    (payments : List interaction.ManaPool) (a : Action) (hi : hand.val < (seat g).hand.length)
    (h : a ∈ cardChoices ability hand targets payments) : SharedActionFilter.Safe g a := by
  cases ability with
  | Damage first second =>
    simp only [cardChoices,SharedCastChoices.casts,List.mem_flatMap] at h
    obtain ⟨payment,hpayment,h⟩ := h
    rw [SharedCastTargets.choices_member] at h
    obtain ⟨target,htarget,h⟩ := h
    split_ifs at h
    · obtain ⟨other,hother,distinct,rfl⟩ := h
      exact hi
    · subst a
      exact hi
  | Spell program =>
    cases htarg : program.targets
    case None =>
      simp only [cardChoices,htarg,List.mem_map] at h
      obtain ⟨payment,hpayment,rfl⟩ := h
      trivial
    all_goals
      simp only [cardChoices,htarg,SharedCastChoices.casts,List.mem_flatMap] at h
      obtain ⟨payment,hpayment,h⟩ := h
      rw [SharedCastTargets.choices_member] at h
      obtain ⟨target,htarget,h⟩ := h
      split_ifs at h
      · obtain ⟨other,hother,distinct,rfl⟩ := h
        exact hi
      · subst a
        exact hi
  | Vanilla | PreventDamage _ _ | Triggered _ | Activated _ | Keywords _ | BasicMana _ | GraveyardTrample _ =>
    simp only [cardChoices,List.mem_map] at h
    obtain ⟨payment,hpayment,rfl⟩ := h
    trivial

/-- Generated hand actions cannot make the final program filter index outside
    the actor's hand. -/
theorem hand (g : Game) (pool : interaction.ManaPool) (sorcery : Bool) (targets : List Target)
    (count : Nat) (a : Action)
    (h : HandAction (seat g).hand.val pool sorcery targets count a) : SharedActionFilter.Safe g a := by
  obtain ⟨index,hcount,hindex,eligible,payment,hpay,hmem⟩ := h
  exact card g _ index targets [payment] a hindex hmem

theorem mana (g : Game) (pool : interaction.ManaPool) (board : List Permanent) (a : Action)
    (h : a ∈ InteractionManaMenu.menu pool board) : SharedActionFilter.Safe g a := by
  simp only [InteractionManaMenu.menu,List.mem_flatMap] at h
  obtain ⟨p,hp,ha⟩ := h
  split_ifs at ha <;> simp_all [SharedActionFilter.Safe]

#print axioms hand
end SharedMenuSafety
