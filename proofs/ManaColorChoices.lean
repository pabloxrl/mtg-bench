import ManaColorResources

open Aeneas Aeneas.Std mtg_engine
namespace ManaColorChoices

/-- A corresponding activation uses an actual available source of the same
    color. Equality of total activation-label counts alone does not choose it. -/
theorem corresponding {a b : List Permanent} {pool : interaction.ManaPool} {p : Permanent}
    (same : ManaColorResources.Equivalent a b) (member : p ∈ a)
    (available : InteractionManaMenu.available pool p) :
    ∃ q ∈ b, InteractionManaMenu.available pool q ∧
      (Mana.facts q.card).color = (Mana.facts p.card).color ∧
      Action.ActivateMana q.id ∈ InteractionManaMenu.menu pool b := by
  have flags := (ManaColorResources.available_iff pool p).mp available
  have source : Mana.available p = true := (Bool.and_eq_true_iff.mp flags).1
  have room := (Bool.and_eq_true_iff.mp flags).2
  have positive : 0 < ManaColorResources.count a (Mana.facts p.card).color := by
    apply List.length_pos_iff.mpr
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨member,by simp [Mana.matching,source]⟩)
  rw [same.2] at positive
  obtain ⟨q,hq,flag,color⟩ := ManaColorResources.witness positive
  have offered : InteractionManaMenu.available pool q := by
    apply (ManaColorResources.available_iff pool q).mpr
    simp only [flag,color,room,Bool.true_and]
  exact ⟨q,hq,offered,color,(InteractionManaMenu.menu_membership pool b q.id).mpr ⟨q,hq,rfl,offered⟩⟩

end ManaColorChoices
