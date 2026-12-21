import InteractionManaInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InteractionPriorityActions
open DeploymentAPI

theorem cast_kind {hand pool timing targets count action}
    (h : InteractionHandCastMenu.HandAction hand pool timing targets count action) :
    InteractionCastSelection.IsSpell action := by
  obtain ⟨index,hb,hi,eligible,pay,payable,member⟩ := h
  cases action <;> try trivial
  all_goals
    unfold InteractionCardCastMenu.cardChoices at member
    cases hab : (Mana.facts hand[index.val]!).ability <;> simp only [hab] at member
  all_goals
    simp [InteractionSpellCastMenu.casts,InteractionTargetMenu.choices,
      InteractionTargetMenu.seconds] at member
  all_goals try (split at member)
  all_goals try (split_ifs at member)
  all_goals simp_all [InteractionTargetMenu.choices,InteractionTargetMenu.seconds]

theorem sorcery_phase {g} (h : InteractionGameCastMenu.sorcery g = true) :
    g.priority_point = none ∧ (g.phase = .Main1 ∨ g.phase = .Main2) := by
  simp only [InteractionGameCastMenu.sorcery,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨by simpa using h.1.1.1.1,?_⟩
  have main := h.2
  cases phase : g.phase <;> simp_all [InteractionPriority.main]

/-- Every legal non-pass priority choice is accepted and preserves the full turn invariant.
    Legacy Cast and declaration actions are excluded by the actual menu theorem. -/
@[step] theorem accepted_nonpass {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (action : Action) (member : action ∈ actions.val) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  have menu := InteractionCastInvariant.menu h.toInv live priority
  rw [actual,WP.spec_ok] at menu
  rcases menu action member with land | cast | mana | pass | concede
  · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
    obtain ⟨point,main⟩ := sorcery_phase land.1
    have domain := DeploymentInvariant.domain h.toInv main point live
    have order := DeploymentAPI.domain_menu g domain
    rw [actual,WP.spec_ok] at order
    apply TurnFrames.play_land h main point live i
    rw [← order]
    exact member
  · have kind := cast_kind cast
    cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
    all_goals try contradiction
    case CastPaid i payment =>
      apply WP.spec_mono (InteractionCastInvariant.paid h phase priority live actions actual i payment member)
      exact fun _ hr => ⟨hr.1,hr.2.1⟩
    case CastTargeted i payment targets =>
      apply WP.spec_mono (InteractionCastInvariant.targeted h phase priority live actions actual i payment targets member)
      exact fun _ hr => ⟨hr.1,hr.2.1⟩
  · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
    exact InteractionManaInvariant.activates h phase priority live actions actual id member
  · exact False.elim (notpass pass)
  · subst action
    exact TurnFrames.concede h live

end InteractionPriorityActions
