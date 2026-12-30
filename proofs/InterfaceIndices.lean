import InterfaceAPI

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceIndices
open DeploymentAPI OpeningActions

def Bounded (g : Game) (a : Action) : Prop := match a with
  | .Bottom i | .PlayLand i | .CastPaid i _ | .CastTargeted i _ _ | .Discard i => i.val < (seat g).hand.length
  | _ => True

theorem priority_indices {g a} (hh : (seat g).hand.length ≤ 40)
    (member : InteractionMainMenu.Member g a) : Bounded g a := by
  rcases member with land | cast | mana | rfl | rfl
  · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
    obtain ⟨_,c,lookup,_,_⟩ := InteractionMainMenu.land_member g i hh (Or.inl land)
    simpa [Bounded,activation_seat] using (List.getElem?_eq_some_iff.mp lookup).1
  · have kind := ActivatedPriorityActions.cast_kind cast
    cases a <;> simp only [InteractionCastSelection.IsSpell] at kind
    all_goals try contradiction
    case CastPaid i pay =>
      simpa [Bounded,activation_seat] using (InteractionCastSelection.paid _ _ _ _ _ i pay cast).1
    case CastTargeted i pay targets =>
      simpa [Bounded,activation_seat] using (InteractionCastSelection.targeted _ _ _ _ _ i pay targets cast).1
  · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
    trivial
  all_goals trivial

theorem menu_indices {decks g} (h : InterfaceSafety.Domain decks g) {actions}
    (hm : InterfaceMenu.Menu g actions) : ∀ a ∈ actions, Bounded g a := by
  by_cases live : g.outcome = none
  · have core := (h live).state.live.combat.turn.state.core
    have hh : (seat g).hand.length ≤ 40 := by
      have total := ActivatedInventory.seat_total (ActivatedGlobal.playerDecks decks) g core.structural.inventory g.actor
      rw [← seat_at]
      omega
    by_cases priority : InteractionInvariant.HasPriority g
    · obtain ⟨actual,returned,_,ordered⟩ := InteractionEffects.exact_result _ _
        (SpellLegalMenu.from_physical_inventory (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority)
      have specified := ActivatedGlobalMenu.total decks g h
      rw [returned,WP.spec_ok] at specified
      have same := InterfaceMenu.unique hm specified
      intro a member
      have offered : a ∈ SpellLegalMenu.menu g := by simpa only [← ordered,← same] using member
      rcases ActivatedMenuMembership.member (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.legacy a offered with ordinary | activation
      · exact priority_indices hh ordinary
      · obtain ⟨id,payment,targets,rfl⟩ := SpellMenuMembership.activation_shape g a activation
        trivial
    have point : g.priority_point = none := by
      cases eq : g.priority_point with
      | none => rfl
      | some window => exact False.elim (priority (by simp [InteractionInvariant.HasPriority,eq]))
    unfold InterfaceMenu.Menu at hm
    simp only [live,point,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hm
    cases hp : g.phase <;> simp only [hp] at hm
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
      exact False.elim (priority (by simp [InteractionInvariant.HasPriority,hp]))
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
        cases a <;> simp_all [Bounded,AdvancedMenus.choices]
    case Cleanup =>
      subst actions
      intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha | rfl
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
        have hn := List.mem_range.mp hi
        simpa [Bounded,DeploymentMenus.index_nat i (by omega)] using hn
      · trivial

  · have over : g.outcome.isSome = true := by cases eq : g.outcome <;> simp_all
    simp [InterfaceMenu.Menu,over] at hm
    subst actions
    simp

/-- All five hand-index constructors reject every out-of-range index in every
    phase. Wrong callers and terminal attempts are covered by apply_exact. -/
theorem rejected {decks g} (h : InterfaceSafety.Domain decks g) (ho : g.outcome = none)
    (a : Action) (hi : ¬Bounded g a) :
    Game.apply g g.actor a ⦃ r => r.1 = .Err (.IllegalAction a g.phase) ∧ r.2 = g ⦄ := by
  apply WP.spec_mono (ActivatedGlobalMenu.rejected decks g h ho a ?_)
  · exact fun r result => ⟨result.1,result.2.1⟩
  · intro actions hm ha
    exact hi (menu_indices h hm a ha)

end InterfaceIndices
