import ManaColorObservation
import ManaColorChoices

open Aeneas Aeneas.Std mtg_engine
namespace ManaColorOrder
open ManaColorResources
noncomputable section

/-- Available capacity is ordered independently for every immutable source color. -/
def Covers (a b : List Permanent) : Prop := total a ≤ total b ∧ ∀ color, count a color ≤ count b color

theorem of_equivalent {a b} (same : Equivalent a b) : Covers a b :=
  ⟨Nat.le_of_eq same.1,fun color => Nat.le_of_eq (same.2 color)⟩

theorem selected_le {a b} (h : Covers a b) (select : cards.Color → Bool) :
    (a.filter (fun p => Mana.available p && select (Mana.facts p.card).color)).length ≤
      (b.filter (fun p => Mana.available p && select (Mana.facts p.card).color)).length := by
  rw [selected_count,selected_count]
  have green := h.2 .Green
  have white := h.2 .White
  have red := h.2 .Red
  have blue := h.2 .Blue
  split_ifs <;> omega

theorem menus_le {a b} (h : Covers a b) (pool : interaction.ManaPool) :
    (InteractionManaMenu.menu pool a).length ≤ (InteractionManaMenu.menu pool b).length := by
  rw [menu_count,menu_count]
  exact selected_le h (room pool)

theorem corresponding {a b : List Permanent} {pool : interaction.ManaPool} {p : Permanent}
    (same : Covers a b) (member : p ∈ a)
    (available : InteractionManaMenu.available pool p) :
    ∃ q ∈ b, InteractionManaMenu.available pool q ∧
      (Mana.facts q.card).color = (Mana.facts p.card).color ∧
      Action.ActivateMana q.id ∈ InteractionManaMenu.menu pool b := by
  have flags := (available_iff pool p).mp available
  have source : Mana.available p = true := (Bool.and_eq_true_iff.mp flags).1
  have room := (Bool.and_eq_true_iff.mp flags).2
  have positive : 0 < count a (Mana.facts p.card).color := by
    apply List.length_pos_iff.mpr
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨member,by simp [Mana.matching,source]⟩)
  have more := same.2 (Mana.facts p.card).color
  obtain ⟨q,hq,flag,color⟩ := witness (show 0 < count b (Mana.facts p.card).color by omega)
  have offered : InteractionManaMenu.available pool q := by
    apply (available_iff pool q).mpr
    simp only [flag,color,room,Bool.true_and]
  exact ⟨q,hq,offered,color,(InteractionManaMenu.menu_membership pool b q.id).mpr ⟨q,hq,rfl,offered⟩⟩

theorem activation {a b i j p q} (same : Covers a b)
    (left : a[i]? = some p) (right : b[j]? = some q)
    (availableLeft : Mana.available p = true) (availableRight : Mana.available q = true)
    (color : (Mana.facts p.card).color = (Mana.facts q.card).color) :
    Covers (Deployment.tapped a [i]) (Deployment.tapped b [j]) := by
  constructor
  · have one := tapped_total a i p left
    have two := tapped_total b j q right
    simp only [availableLeft,availableRight,ite_true] at one two
    have before := same.1
    omega
  · intro query
    have one := tapped_count a i p left query
    have two := tapped_count b j q right query
    have delta : Mana.matching query p = Mana.matching query q := by
      simp only [Mana.matching,availableLeft,availableRight,color]
    rw [delta] at one
    have before := same.2 query
    omega

theorem spent_one {a b i p} (same : Covers a b) (left : a[i]? = some p) :
    Covers (Deployment.tapped a [i]) b := by
  constructor
  · have amount := tapped_total a i p left
    have before := same.1
    omega
  · intro query
    have amount := tapped_count a i p left query
    have before := same.2 query
    omega

theorem append {a b} (same : Covers a b) (p : Permanent) : Covers (a ++ [p]) (b ++ [p]) := by
  constructor
  · simpa only [total,List.filter_append,List.length_append] using Nat.add_le_add_right same.1 (total [p])
  · intro color
    rw [count_append,count_append]
    exact Nat.add_le_add_right (same.2 color) _

theorem cleared {a b} (same : Covers a b) : Covers (a.map TurnSeats.cleared) (b.map TurnSeats.cleared) := by
  constructor
  · change ManaGame.ready _ ≤ ManaGame.ready _
    rw [ManaGame.ready_cleared,ManaGame.ready_cleared]
    exact same.1
  · intro color
    rw [ManaColorObservation.cleared_count,ManaColorObservation.cleared_count]
    exact same.2 color

theorem survivors {a b} (same : Covers a b) (dt : Array Bool 240#usize) :
    Covers (AdvancedDeaths.survivors dt a) (AdvancedDeaths.survivors dt b) := by
  constructor
  · change ManaGame.ready _ ≤ ManaGame.ready _
    rw [ManaGame.ready_survivors,ManaGame.ready_survivors]
    exact same.1
  · intro color
    rw [ManaColorObservation.survivors_count,ManaColorObservation.survivors_count]
    exact same.2 color

end
end ManaColorOrder
