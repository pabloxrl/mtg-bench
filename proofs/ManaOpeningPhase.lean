import ManaBisimState

open Aeneas Aeneas.Std mtg_engine
namespace ManaBisim

def Opening : Action → Prop
  | .Keep | .Mulligan | .Bottom _ => True
  | _ => False

/-- Opening-only decisions cannot be offered in a shared priority window. -/
theorem opening_phase {decks g actions a} (domain : DeploymentInvariant.Inv decks g)
    (hm : InterfaceMenu.Menu g actions) (ha : a ∈ actions) (hoa : Opening a) :
    g.phase = .Mulligan ∨ g.phase = .Bottom := by
  have live : g.outcome = none := by
    cases outcome : g.outcome with
    | none => rfl
    | some result => simp [InterfaceMenu.Menu,outcome] at hm; subst actions; simp at ha
  have notPriority : ¬InteractionInvariant.HasPriority g := by
    intro priority
    obtain ⟨actual,legal,specified⟩ := InterfaceClone.returns (InterfaceMenu.total domain)
    have same := InterfaceMenu.unique hm specified
    have choices := InteractionCastInvariant.menu domain live priority
    rw [legal,WP.spec_ok] at choices
    have offered := (choices a).mp (same ▸ ha)
    rcases offered with land | cast | mana | pass | concede
    · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
      exact hoa
    · have spell := InteractionPriorityActions.cast_kind cast
      cases a <;> simp_all [Opening,InteractionCastSelection.IsSpell]
    · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
      exact hoa
    · subst a; exact hoa
    · subst a; exact hoa
  have point : g.priority_point = none := by
    cases h : g.priority_point with
    | none => rfl
    | some window => exact False.elim (notPriority (by simp [InteractionInvariant.HasPriority,h]))
  unfold InterfaceMenu.Menu at hm
  simp only [live,point,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hm
  cases phase : g.phase <;> simp only [phase] at hm
  case Mulligan | Bottom => simp
  case Main1 | Main2 => exact False.elim (notPriority (by simp [InteractionInvariant.HasPriority,phase]))
  case Attack =>
    subst actions
    cases a <;> simp_all [Opening,CombatAPI.attackMenu,CombatMenus.attacks]
  case Block =>
    subst actions
    cases a <;> simp_all [Opening,CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices]
  case Damage =>
    rcases hm with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩ <;>
      cases a <;> simp_all [Opening,AdvancedMenus.choices]
  case Cleanup =>
    subst actions
    cases a <;> simp_all [Opening,TurnMenus.discards]

end ManaBisim
