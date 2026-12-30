import Composition

open Aeneas Aeneas.Std mtg_engine
namespace InteractionDecisionPhase

def Kind : Action → Prop
  | .Attack _ | .Discard _ | .Assign _ _ | .AssignPlayer _ => True
  | _ => False

def Phase (g : Game) : Action → Prop
  | .Attack _ => g.phase = .Attack
  | .Discard _ => g.phase = .Cleanup
  | .Assign _ _ | .AssignPlayer _ => g.phase = .Damage
  | _ => True

theorem closed {decks g actions a} (domain : ActivatedGlobal.Inv decks g)
    (kind : Kind a) (menu : InterfaceMenu.Menu g actions) (member : a ∈ actions) :
    g.priority_point = none ∧ Phase g a := by
  have live : g.outcome = none := by
    cases outcome : g.outcome with
    | none => rfl
    | some result => simp [InterfaceMenu.Menu,outcome] at menu; subst actions; simp at member
  have not_priority : ¬InteractionInvariant.HasPriority g := by
    intro priority
    obtain ⟨actual,legal,specified⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total decks g domain)
    have same := InterfaceMenu.unique menu specified
    have core := (domain live).state.live.combat.turn.state.core
    have choices := SpellLegalMenu.from_physical_inventory (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority
    rw [legal,WP.spec_ok] at choices
    have offered := ActivatedMenuMembership.member (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.legacy a (by simpa only [← choices.2] using (same ▸ member))
    rcases offered with old | activation
    · rcases old with land | cast | mana | pass | concede
      · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
        exact kind
      · have spell := ActivatedPriorityActions.cast_kind cast
        cases a <;> simp_all [Kind,InteractionCastSelection.IsSpell]
      · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
        exact kind
      · subst a; exact kind
      · subst a; exact kind
    · obtain ⟨id,payment,targets,rfl⟩ := SpellMenuMembership.activation_shape g a activation
      exact kind
  have point : g.priority_point = none := by
    cases h : g.priority_point with
    | none => rfl
    | some window => exact False.elim (not_priority (by simp [InteractionInvariant.HasPriority,h]))
  refine ⟨point,?_⟩
  unfold InterfaceMenu.Menu at menu
  simp only [live,point,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
  cases phase : g.phase <;> simp only [phase] at menu
  case Main1 | Main2 => exact False.elim (not_priority (by simp [InteractionInvariant.HasPriority,phase]))
  case Mulligan =>
    split at menu <;> subst actions <;> cases a <;> simp_all [Kind]
  case Bottom =>
    subst actions
    cases a <;> simp_all [Kind,OpeningActions.bottoms]
  case Attack =>
    subst actions
    cases a <;> simp_all [Kind,Phase,CombatAPI.attackMenu,CombatMenus.attacks]
  case Block =>
    subst actions
    cases a <;> simp_all [Kind,CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices]
  case Damage =>
    rcases menu with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩ <;>
      cases a <;> simp_all [Kind,Phase,AdvancedMenus.choices]
  case Cleanup =>
    subst actions
    cases a <;> simp_all [Kind,Phase,TurnMenus.discards]

theorem damage_actor {decks g} (h : ActivatedGlobal.Live decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = none) : g.actor = g.active :=
  h.flow.activeActor point (Or.inr (Or.inl phase))

#print axioms closed
end InteractionDecisionPhase
