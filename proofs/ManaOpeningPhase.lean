import ManaBisimState

open Aeneas Aeneas.Std mtg_engine
namespace ManaBisim

def Opening : Action → Prop
  | .Keep | .Mulligan | .Bottom _ => True
  | _ => False

/-- Opening-only decisions cannot be offered in a shared priority window. -/
theorem opening_phase {decks g actions a} (domain : InterfaceSafety.Domain decks g)
    (hm : InterfaceMenu.Menu g actions) (ha : a ∈ actions) (hoa : Opening a) :
    g.phase = .Mulligan ∨ g.phase = .Bottom := by
  have live : g.outcome = none := by
    cases outcome : g.outcome with
    | none => rfl
    | some result => simp [InterfaceMenu.Menu,outcome] at hm; subst actions; simp at ha
  have notPriority : ¬InteractionInvariant.HasPriority g := by
    intro priority
    obtain ⟨actual,legal,specified⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total decks g domain)
    have same := InterfaceMenu.unique hm specified
    have core := (domain live).state.live.combat.turn.state.core
    have choices := SpellLegalMenu.from_physical_inventory (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority
    rw [legal,WP.spec_ok] at choices
    have offered := ActivatedMenuMembership.member (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.legacy a (by simpa only [← choices.2] using (same ▸ ha))
    rcases offered with old | activation
    · rcases old with land | cast | mana | pass | concede
      · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
        exact hoa
      · have spell := ActivatedPriorityActions.cast_kind cast
        cases a <;> simp_all [Opening,InteractionCastSelection.IsSpell]
      · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
        exact hoa
      · subst a; exact hoa
      · subst a; exact hoa
    · obtain ⟨id,payment,targets,rfl⟩ := SpellMenuMembership.activation_shape g a activation
      exact hoa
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
