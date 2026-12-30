import Composition

open Aeneas Aeneas.Std mtg_engine
namespace InteractionTiming

def IndexedPriority : Action → Prop
  | .PlayLand _ | .CastPaid _ _ | .CastTargeted _ _ _ | .ActivateMana _ | .Activate _ _ _ | .Pass => True
  | _ => False

/-- Spell and land choices occur only in a priority window, even while the underlying
    phase still names an attacker, blocker or damage decision. -/
theorem choice_priority {g actions a} (spell : IndexedPriority a)
    (menu : InterfaceMenu.Menu g actions) (member : a ∈ actions) :
    InteractionInvariant.HasPriority g := by
  cases point : g.priority_point with
  | some window => simp [InteractionInvariant.HasPriority,point]
  | none =>
    cases outcome : g.outcome with
    | some result => simp [InterfaceMenu.Menu,outcome] at menu; subst actions; simp at member
    | none =>
      cases phase : g.phase with
      | Main1 | Main2 => simp [InteractionInvariant.HasPriority,phase]
      | Mulligan =>
        simp [InterfaceMenu.Menu,outcome,point,phase] at menu
        rw [menu] at member
        cases a <;> simp only [IndexedPriority] at spell
        all_goals try contradiction
        all_goals split at member <;> simp_all
      | Bottom | Cleanup =>
        simp [InterfaceMenu.Menu,outcome,point,phase,OpeningActions.bottoms,TurnMenus.discards] at menu
        rw [menu] at member
        cases a <;> simp_all [IndexedPriority]
      | Attack =>
        simp [InterfaceMenu.Menu,outcome,point,phase,CombatAPI.attackMenu,CombatMenus.attacks] at menu
        rw [menu] at member
        cases a <;> simp_all [IndexedPriority]
      | Block =>
        simp [InterfaceMenu.Menu,outcome,point,phase,CombatAPI.blockMenu,CombatMenus.blocks] at menu
        rw [menu] at member
        cases a <;> simp only [IndexedPriority] at spell
        all_goals try contradiction
        all_goals
          simp [List.mem_flatMap,CombatMenus.blockChoices] at member
      | Damage =>
        simp only [InterfaceMenu.Menu,outcome,point,Option.isSome_none,Bool.false_eq_true,↓reduceIte,phase] at menu
        rcases menu with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩
        all_goals cases a <;> simp_all [IndexedPriority,AdvancedMenus.choices]

def Sorcery (g : Game) : Prop :=
  g.actor = g.active ∧ (g.phase = .Main1 ∨ g.phase = .Main2) ∧
  g.priority_point = none ∧ g.stack.val = []

theorem sorcery {decks g} (h : DeploymentInvariant.Inv decks g)
    (timing : InteractionGameCastMenu.sorcery g = true) : Sorcery g := by
  obtain ⟨point,phase⟩ := ActivatedPriorityActions.sorcery_phase timing
  obtain ⟨actor,stack⟩ := DeploymentInvariant.sorcery_owner h timing
  exact ⟨actor,phase,point,stack⟩

theorem current_sorcery {decks g} (h : ActivatedGlobal.Live decks g)
    (timing : InteractionGameCastMenu.sorcery g = true) : Sorcery g := by
  obtain ⟨point,phase⟩ := ActivatedPriorityActions.sorcery_phase timing
  have active := h.state.live.combat.turn.state.core.structural.protocol.active
  simp only [InteractionGameCastMenu.sorcery,Bool.and_eq_true,decide_eq_true_eq] at timing
  have owner := timing.1.1.2
  have eq : g.actor = g.priority.active := by
    cases a : g.actor <;> cases b : g.priority.active <;>
      simp only [InteractionPriority.same,a,b] at owner <;> first | rfl | contradiction
  exact ⟨eq.trans active,phase,point,timing.1.2⟩

theorem creature_timing (card : cards.Card) (supported : card.val < 37)
    (ability : ∀ a b, (Mana.facts card).ability ≠ .Damage a b) (timing : Bool)
    (eligible : InteractionCastTiming.eligible card timing = true) : timing = true := by
  have permanent := InteractionLandMenu.nondamage_card card supported ability
  have finite : ∃ n : Fin 34, card = Usize.ofNat n.val (by scalar_tac) := by
    refine ⟨⟨card.val,permanent⟩,?_⟩; scalar_tac
  obtain ⟨n,equal⟩ := finite
  rw [equal] at eligible
  fin_cases n <;> simpa [InteractionCastTiming.eligible,Mana.facts,Mana.catalog,cards.CATALOG] using eligible

/-- Untargeted paid choices include the selected draw sorceries. Instant
    programs require targets and cannot enter this action constructor. -/
theorem paid_timing {hand pool timing targets count i payment}
    (supported : ∀ c ∈ hand, c.val < 52)
    (choice : InteractionHandCastMenu.HandAction hand pool timing targets count (.CastPaid i payment)) : timing = true := by
  obtain ⟨index,hcount,hi,eligible,offer,payable,member⟩ := choice
  have memberCard : hand[index.val]! ∈ hand := by
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have hc := supported hand[index.val]! memberCard
  have finite : ∃ c : Fin 52, hand[index.val]! = Usize.ofNat c.val (by scalar_tac) := by
    refine ⟨⟨hand[index.val]!.val,hc⟩,?_⟩; scalar_tac
  obtain ⟨c,equal⟩ := finite
  rw [equal] at eligible member
  fin_cases c <;> simp [InteractionCastTiming.eligible,Mana.facts,Mana.catalog,cards.CATALOG] at eligible
  all_goals try exact eligible
  all_goals
    simp [InteractionCardCastMenu.cardChoices,Mana.facts,Mana.catalog,cards.CATALOG,
      InteractionSpellCastMenu.casts,InteractionTargetMenu.choices,InteractionTargetMenu.seconds,
      SpellCastMenu.two] at member
  all_goals try (split at member)
  all_goals simp_all [InteractionTargetMenu.choices,InteractionTargetMenu.seconds]

@[step] theorem paid {decks g} (h : InterfaceSafety.Domain decks g) (p : Player)
    (i : Usize) (payment : interaction.ManaPool) :
    Game.apply g p (.CastPaid i payment) ⦃ r => r.1 = .Ok () → Sorcery g ∧ p = g.active ⦄ := by
  apply WP.spec_mono (InterfaceAPI.apply_exact h p (.CastPaid i payment))
  intro r legal ok
  obtain ⟨live,actor,actions,menu,member⟩ := legal.1.mp ok
  have priority := choice_priority (a := .CastPaid i payment) trivial menu member
  have core := (h live).state.live.combat.turn.state.core
  obtain ⟨actual,actual_eq,_,ordered⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority)
  have specified := ActivatedGlobalMenu.total decks g h
  rw [actual_eq,WP.spec_ok] at specified
  have same := InterfaceMenu.unique menu specified
  have offered : ∀ a ∈ actual.val, SpellMenuMembership.Member g a := by
    intro a present
    exact ActivatedMenuMembership.member (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.legacy a
      (by simpa only [ordered] using present)
  have choice := InteractionCastSelection.expanded_member_spell g (.CastPaid i payment) trivial (offered _ (same ▸ member))
  have supported : ∀ c ∈ (InteractionActivation.seat g).hand.val, c.val < 52 := by
    intro c member
    apply ActivatedInventory.supported_legacy (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.legacy g.actor
    simp [ActivatedInventory.inventory,InteractionInventory.seatCards]
    exact Or.inl (by simpa only [DeploymentAPI.activation_seat] using member)
  have timing := current_sorcery (h live) (paid_timing supported choice)
  exact ⟨timing,actor.trans timing.1⟩

@[step] theorem land {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (i : Usize) :
    Game.apply g p (.PlayLand i) ⦃ r => r.1 = .Ok () → Sorcery g ∧ p = g.active ⦄ := by
  apply WP.spec_mono (InterfaceAPI.apply_exact h p (.PlayLand i))
  intro r legal ok
  obtain ⟨live,actor,actions,menu,member⟩ := legal.1.mp ok
  have priority := choice_priority (a := .PlayLand i) trivial menu member
  have core := (h live).state.live.combat.turn.state.core
  obtain ⟨actual,actual_eq,_,ordered⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority)
  have specified := ActivatedGlobalMenu.total decks g h
  rw [actual_eq,WP.spec_ok] at specified
  have same := InterfaceMenu.unique menu specified
  have offered : ∀ a ∈ actual.val, SpellMenuMembership.Member g a := by
    intro a present
    exact ActivatedMenuMembership.member (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.legacy a
      (by simpa only [ordered] using present)
  have bound : (InteractionActivation.seat g).hand.length ≤ 40 := by
    have total := ActivatedInventory.seat_total (ActivatedGlobal.playerDecks decks) g core.structural.inventory g.actor
    rw [InteractionInventory.actor_seat] at total
    omega
  have choice := InteractionMainMenu.land_member g i bound (SpellMenuMembership.ordinary g (.PlayLand i) (offered _ (same ▸ member)) (by intros; simp))
  have timing := current_sorcery (h live) choice.1
  exact ⟨timing,actor.trans timing.1⟩

@[step] theorem targeted {decks g} (h : InterfaceSafety.Domain decks g) (p : Player)
    (i : Usize) (payment : interaction.ManaPool) (targets : Targets) :
    Game.apply g p (.CastTargeted i payment targets) ⦃ r => r.1 = .Ok () →
      InteractionInvariant.HasPriority g ∧ p = g.priority.holder ∧
      ((Mana.facts (InteractionActivation.seat g).hand.val[i.val]!).card_type = .Instant ∨ Sorcery g) ⦄ := by
  apply WP.spec_mono (InterfaceAPI.apply_exact h p (.CastTargeted i payment targets))
  intro r legal ok
  obtain ⟨live,actor,actions,menu,member⟩ := legal.1.mp ok
  have priority := choice_priority (a := .CastTargeted i payment targets) trivial menu member
  have core := (h live).state.live.combat.turn.state.core
  obtain ⟨actual,actual_eq,_,ordered⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority)
  have specified := ActivatedGlobalMenu.total decks g h
  rw [actual_eq,WP.spec_ok] at specified
  have same := InterfaceMenu.unique menu specified
  have offered : ∀ a ∈ actual.val, SpellMenuMembership.Member g a := by
    intro a present
    exact ActivatedMenuMembership.member (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.legacy a
      (by simpa only [ordered] using present)
  have choice := InteractionCastSelection.expanded_member_spell g (.CastTargeted i payment targets) trivial (offered _ (same ▸ member))
  have eligible := (InteractionCastSelection.targeted _ _ _ _ _ i payment targets choice).2.1
  refine ⟨priority,actor.trans (core.structural.protocol.owner priority).symm,?_⟩
  cases card_type : (Mana.facts (InteractionActivation.seat g).hand.val[i.val]!).card_type
  case Instant => exact Or.inl rfl
  all_goals
    simp only [InteractionCastTiming.eligible,card_type] at eligible
    first | contradiction | exact Or.inr (current_sorcery (h live) eligible)

end InteractionTiming
