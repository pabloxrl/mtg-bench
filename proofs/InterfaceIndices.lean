import InterfaceAPI

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceIndices
open DeploymentAPI OpeningActions

def Bounded (g : Game) (a : Action) : Prop := match a with
  | .Bottom i | .PlayLand i | .Cast i | .Discard i => i.val < (seat g).hand.length
  | _ => True

theorem choices (g : Game) (s : Seat) (i : Nat) (hi : i < s.hand.length)
    (hb : s.hand.length ≤ 40) (a : Action) (ha : a ∈ DeploymentMenus.choices g s i) :
    match a with
    | .PlayLand j | .Cast j => j.val < s.hand.length
    | _ => False := by
  have hib : i ≤ 40 := by omega
  change i < s.hand.val.length at hi
  unfold DeploymentMenus.choices at ha
  split at ha <;> try simp_all
  split_ifs at ha <;> simp_all only [List.mem_singleton,List.not_mem_nil]
  all_goals subst a; simp [DeploymentMenus.index_nat i hib,hi]

theorem menu_indices {decks g} (h : DeploymentInvariant.Inv decks g) {actions}
    (hm : InterfaceMenu.Menu g actions) : ∀ a ∈ actions, Bounded g a := by
  have hh : (seat g).hand.length ≤ 40 := by
    simpa [TwoDeck.abstract,TwoDeck.seat,seat_at] using (h.valid.1 (TwoDeck.player g.actor)).2.2.1
  unfold InterfaceMenu.Menu at hm
  split at hm
  · subst actions; simp
  · cases hp : g.phase <;> simp only [hp] at hm
    case Mulligan =>
      split at hm <;> subst actions <;> simp [Bounded]
    case Bottom =>
      subst actions
      intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha | rfl
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
        have hn := List.mem_range.mp hi
        simpa [Bounded,DeploymentMenus.index_nat i (by omega)] using hn
      · trivial
    case Main1 | Main2 =>
      subst actions
      intro a ha
      simp only [DeploymentMenus.menu,List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
      rcases ha with ha | rfl | rfl
      · obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
        have hn := List.mem_range.mp hi
        have hc := choices g (seat g) i (by simpa [seat_at] using hn) hh a (by simpa [seat_at] using ha)
        cases a <;> simp_all [Bounded]
      · trivial
      · trivial
    case Attack =>
      subst actions
      intro a ha
      simp only [CombatAPI.attackMenu,List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
      rcases ha with ha | rfl | rfl
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha; trivial
      · trivial
      · trivial
    case Block =>
      subst actions
      intro a ha
      simp only [CombatAPI.blockMenu,List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
      rcases ha with ha | rfl | rfl
      · obtain ⟨p,_,ha⟩ := List.mem_flatMap.mp ha
        unfold CombatMenus.blockChoices at ha
        split_ifs at ha <;> try simp at ha
        obtain ⟨c,_,rfl⟩ := ha; trivial
      · trivial
      · trivial
    case Damage =>
      rcases hm with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩
      · simp [Bounded]
      · intro a ha
        simp only [List.mem_append,List.mem_singleton] at ha
        rcases ha with ha | rfl
        · obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; trivial
        · trivial
    case Cleanup =>
      subst actions
      intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha | rfl
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
        have hn := List.mem_range.mp hi
        simpa [Bounded,DeploymentMenus.index_nat i (by omega)] using hn
      · trivial

/-- All four hand-index constructors reject every out-of-range index in every
    phase. Wrong callers and terminal attempts are covered by apply_exact. -/
theorem rejected {decks g} (h : DeploymentInvariant.Inv decks g) (ho : g.outcome = none)
    (a : Action) (hi : ¬Bounded g a) :
    Game.apply g g.actor a ⦃ r => r.1 = .Err (.IllegalAction a g.phase) ∧ r.2 = g ⦄ := by
  apply InterfaceMenu.rejected h ho a
  intro actions hm ha
  exact hi (menu_indices h hm a ha)

end InterfaceIndices
