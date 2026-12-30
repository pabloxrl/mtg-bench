import ManaViewTargets

open Aeneas Aeneas.Std mtg_engine
namespace ManaView
open ManaObservation InteractionDecisionProjection

theorem hand_same {g h} (e : Same g h) : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
  rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
  exact e.hand g.actor

theorem pool_same {g h} (e : Same g h) : InteractionActivation.pool g = InteractionActivation.pool h := by
  simp only [InteractionActivation.pool,e.mana,e.actor]

theorem timing_same {g h} (e : Same g h) : InteractionGameCastMenu.sorcery g = InteractionGameCastMenu.sorcery h := by
  simp only [InteractionGameCastMenu.sorcery,e.priority_point,e.priority,e.actor,e.phase,e.stack]

theorem target_projection (ps : List Permanent) :
    InteractionTargetPool.creatures (board ps) = InteractionTargetPool.creatures ps := by
  simp [InteractionTargetPool.creatures,board,List.flatMap_map,Function.comp_def]

theorem targets_same {g h} (e : Same g h) : InteractionTargetPool.targets g = InteractionTargetPool.targets h := by
  have one := congrArg InteractionTargetPool.creatures (e.boards .One).1
  have two := congrArg InteractionTargetPool.creatures (e.boards .Two).1
  simp only [target_projection] at one two
  exact congrArg₂ List.append (congrArg (List.append [.Player .One,.Player .Two]) one) two

theorem casts_same {g h} (e : Same g h) : InteractionGameOrder.casts g = InteractionGameOrder.casts h := by
  unfold InteractionGameOrder.casts
  have hand : (InteractionActivation.seat g).hand = (InteractionActivation.seat h).hand := hand_same e
  rw [hand,pool_same e,timing_same e,targets_same e]

theorem source_project (g : Game) (pool : interaction.ManaPool) (targets : List Target)
    (source : Permanent) :
    ActivatedOuter.sourceActions g pool targets (permanent source) =
      ActivatedOuter.sourceActions g pool targets source := by
  by_cases land : ManaGame.land source = true
  · have cards : source.card.val = 0 ∨ source.card.val = 7 ∨ source.card.val = 19 ∨ source.card.val = 37 := by
      exact (by simpa [ManaGame.land,Bool.or_eq_true,or_assoc] using land : source.token = none ∧ (source.card.val = 0 ∨ source.card.val = 7 ∨ source.card.val = 19 ∨ source.card.val = 37)).2
    rcases cards with hc | hc | hc | hc <;>
      simp [ActivatedOuter.sourceActions,Mana.facts,Mana.catalog,cards.CATALOG,hc]
  · simp [permanent,land]

theorem source_same {g h} (e : Same g h) (pool : interaction.ManaPool)
    (targets : List Target) (source : Permanent) :
    ActivatedOuter.sourceActions g pool targets source =
      ActivatedOuter.sourceActions h pool targets source := by
  have accepted : ∀ effect, ActivatedMenu.accepted g effect = ActivatedMenu.accepted h effect := by
    intro effect; funext targets
    cases effect <;> simp only [ActivatedMenu.accepted,target_choices_equal e]
  unfold ActivatedOuter.sourceActions
  split
  · rfl
  split
  · unfold ActivatedPerSource.menu
    congr 1
    funext payment
    unfold ActivatedPerSource.perPayment
    split <;> simp only [ActivatedPayments.programActions,accepted]
  · rfl

theorem abilities_same {g h} (e : Same g h) :
    (InteractionActivation.seat g).board.val.flatMap
      (ActivatedOuter.sourceActions g (InteractionActivation.pool g) (InteractionTargetPool.targets g)) =
    (InteractionActivation.seat h).board.val.flatMap
      (ActivatedOuter.sourceActions h (InteractionActivation.pool h) (InteractionTargetPool.targets h)) := by
  have projected := (e.boards g.actor).1
  rw [e.actor] at projected
  have original := (e.boards g.actor).1
  have mapped := congrArg (List.flatMap
    (ActivatedOuter.sourceActions g (InteractionActivation.pool g) (InteractionTargetPool.targets g))) original
  simp only [board,List.flatMap_map,Function.comp_def,source_project] at mapped
  simp only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,
    InteractionInventory.actor_seat] at mapped
  rw [e.actor] at mapped
  have funcs : ActivatedOuter.sourceActions g = ActivatedOuter.sourceActions h := by
    funext pool targets source
    exact source_same e pool targets source
  simpa only [pool_same e,targets_same e,funcs,
    InteractionInventory.actor_seat] using mapped

/-- The actual actor's basic sources have their deck's single color even when
that actor is responding during the other player's turn. -/
theorem actor_monocolor {decks g} (h : DeploymentInvariant.Inv decks g)
    (mono : DeploymentInvariant.Monochrome (decks (TwoDeck.player g.actor))) :
    ManaChoices.Monocolor (ManaGame.boardAt g g.actor) (TwoDeck.deckColor (decks (TwoDeck.player g.actor))) := by
  apply DeploymentInvariant.seat_monocolor _ mono
  exact h.valid.1 (TwoDeck.player g.actor)

def colorKind : cards.Color → Usize
  | .White => 0#usize | .Blue => 1#usize | .Red => 3#usize | .Green => 4#usize

theorem mono_kind {ps color} (h : ManaChoices.Monocolor ps color) :
    ∀ p ∈ ps, Mana.available p = true → InteractionManaMenu.kind p.card = colorKind color := by
  intro p member available
  have land : p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37 := by
    exact (by simpa [Mana.available,Bool.and_eq_true,or_assoc] using (Bool.and_eq_true_iff.mp available).1 : p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)).2
  unfold InteractionManaMenu.kind
  rw [h p member land]
  cases color <;> rfl

/-- The projected lists retain every activation occurrence. Each list still
comes from the actual source-ID menu, so offered supplies a corresponding real
legal choice rather than equating different raw menus. -/
theorem mana_labels_same {decks g h} (e : Same g h) (hg : InterfaceSafety.Domain decks g) :
    decisions (InteractionManaMenu.menu (InteractionActivation.pool g) (ManaGame.boardAt g g.actor)) =
      decisions (InteractionManaMenu.menu (InteractionActivation.pool h) (ManaGame.boardAt h h.actor)) := by
  rw [mana_labels,mana_labels,← e.actor,pool_same e]
  rw [ManaColorResources.menus_equal (e.colors g.actor)]

theorem filter_same {g h} (e : Same g h) : SpellActionFilter.legal g = SpellActionFilter.legal h := by
  have hand : (InteractionActivation.seat g).hand = (InteractionActivation.seat h).hand := hand_same e
  funext action
  cases action <;> simp only [SpellActionFilter.legal,hand,target_choices_equal e]

theorem main_menu {decks g h} (e : Same g h) (hg : InterfaceSafety.Domain decks g) :
    decisions (DeploymentMenus.menu g) = decisions (DeploymentMenus.menu h) := by
  have mana := mana_labels_same e hg
  have hand : (InteractionActivation.seat g).hand = (InteractionActivation.seat h).hand := hand_same e
  unfold DeploymentMenus.menu SpellMainMenu.menu
  simp only [decisions,List.map_append]
  rw [timing_same e,hand,e.land,casts_same e,filter_same e,abilities_same e]
  exact congrArg (fun xs => _ ++ xs ++ _) mana

theorem filter_mana (g : Game) (pool : interaction.ManaPool) (ps : List Permanent) :
    (InteractionManaMenu.menu pool ps).filter (SpellActionFilter.legal g) = InteractionManaMenu.menu pool ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold InteractionManaMenu.menu at ih ⊢
    simp only [List.flatMap_cons,List.filter_append]
    by_cases offered : InteractionManaMenu.available pool p <;>
      simp [offered,List.filter_cons,List.filter_nil,SpellActionFilter.legal,ih]

theorem priority_menu {decks g h} (e : Same g h) (hg : InterfaceSafety.Domain decks g) :
    decisions (SpellGameMenu.priority g) = decisions (SpellGameMenu.priority h) := by
  have mana := mana_labels_same e hg
  unfold SpellGameMenu.priority
  simp only [decisions,List.map_append]
  rw [casts_same e,filter_same e,abilities_same e]
  simp only [List.filter_append,filter_mana,List.map_append]
  have mana' := mana
  simp only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,InteractionInventory.actor_seat] at mana'
  simpa only [decisions] using congrArg (fun xs => ((xs ++ _) ++ _) ++ _) mana'

theorem closed_menu_transport {g h} (e : Same g h)
    (point : g.priority_point = none) (not_priority : ¬InteractionInvariant.HasPriority g)
    {actions} (hm : InterfaceMenu.Menu g actions) : InterfaceMenu.Menu h actions := by
  have hh : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
    rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
    exact e.hand g.actor
  have ha : CombatAPI.attackMenu g = CombatAPI.attackMenu h := by
    have he := (menus (e.boards g.actor) (ManaGame.boardAt g g.active) g.combat.val).1
    unfold CombatAPI.attackMenu
    change CombatMenus.attacks g.combat.val (ManaGame.boardAt g g.actor) ++ _ =
      CombatMenus.attacks h.combat.val (ManaGame.boardAt h h.actor) ++ _
    rw [← e.actor,← e.combat,he]
  have hb : CombatAPI.blockMenu g = CombatAPI.blockMenu h := by
    have he := (menus (e.boards g.actor) (ManaGame.boardAt g g.active) g.combat.val).2
    unfold CombatAPI.blockMenu
    change CombatMenus.blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (ManaGame.boardAt g g.actor) ++ _ =
      CombatMenus.blocks (TwoDeck.atPlayer h.seats (TwoDeck.player h.active)).board.val h.combat.val (ManaGame.boardAt h h.actor) ++ _
    have hab := ManaObservation.blocks_attackers (e.boards g.active).1 g.combat.val (ManaGame.boardAt h g.actor)
    change CombatMenus.blocks (ManaGame.boardAt g g.active) g.combat.val (ManaGame.boardAt g g.actor) ++ _ =
      CombatMenus.blocks (ManaGame.boardAt h h.active) h.combat.val (ManaGame.boardAt h h.actor) ++ _
    rw [← e.actor,← e.active,← e.combat,he,hab]
  have hd : ∀ c, CombatPending.Pending g c ↔ CombatPending.Pending h c := by
    intro c
    have he := power_equal (e.boards g.active) c.attacker
    unfold CombatPending.Pending
    change (_ ∧ _ < power (ManaGame.boardAt g g.active) c.attacker ∧ _) ↔
      (_ ∧ _ < power (ManaGame.boardAt h h.active) c.attacker ∧ _)
    have elig := eligible_equal e c
    change (∃ p ∈ CombatPending.board g, _) ↔ (∃ p ∈ CombatPending.board h, _) at elig
    rw [elig,← e.active,he]
  have next : ∀ i, CombatPending.Next g i → CombatPending.Next h i := by
    intro i hi
    cases i with
    | none =>
      intro c hc hp
      exact hi c (by simpa [e.combat] using hc) ((hd c).mpr hp)
    | some i =>
      obtain ⟨hbnd,c,hc,hp,hfirst⟩ := hi
      refine ⟨by simpa [e.combat] using hbnd,c,by simpa [e.combat] using hc,(hd c).mp hp,?_⟩
      intro j hj d he hp
      exact hfirst j hj d (by simpa [e.combat] using he) ((hd d).mpr hp)
  unfold InterfaceMenu.Menu at hm ⊢
  rw [← e.outcome,← e.phase,← e.priority_point]
  simp only [point,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hm ⊢
  cases ho : g.outcome with
  | some o => simpa only [ho,Option.isSome_some,↓reduceIte] using hm
  | none =>
    simp only [ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hm ⊢
    cases hp : g.phase <;> simp only [hp] at hm ⊢
    · simpa only [e.mulligans,e.actor] using hm
    · simpa only [hh] using hm
    · exact False.elim (not_priority (by simp [InteractionInvariant.HasPriority,hp]))
    · exact hm.trans ha
    · exact hm.trans hb
    · rcases hm with ⟨hi,he⟩ | ⟨i,c,hi,hc,he⟩
      · exact Or.inl ⟨next none hi,he⟩
      · exact Or.inr ⟨i,c,next (some i) hi,by simpa [e.combat] using hc,he.trans (by simp only [AdvancedMenus.choices,permitted_equal e c])⟩
    · exact False.elim (not_priority (by simp [InteractionInvariant.HasPriority,hp]))
    · simpa only [hh] using hm


/-- Priority menus agree after abstracting only interchangeable source identity.
Closed declaration/allocation menus still agree in their original exact order. -/
theorem menu_transport {decks g h left right} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (lm : InterfaceMenu.Menu g left)
    (rm : InterfaceMenu.Menu h right) : decisions left = decisions right := by
  cases outcome : g.outcome with
  | some result =>
    have other : h.outcome = some result := e.outcome.symm.trans outcome
    simp [InterfaceMenu.Menu,outcome] at lm
    simp [InterfaceMenu.Menu,other] at rm
    rw [lm,rm]
  | none =>
    have other : h.outcome = none := e.outcome.symm.trans outcome
    cases point : g.priority_point with
    | some window =>
      have other_point : h.priority_point = some window := e.priority_point.symm.trans point
      have left_eq : left = SpellGameMenu.priority g := by simpa [InterfaceMenu.Menu,outcome,point] using lm
      have right_eq : right = SpellGameMenu.priority h := by simpa [InterfaceMenu.Menu,other,other_point] using rm
      rw [left_eq,right_eq]
      exact priority_menu e hg
    | none =>
      by_cases main : g.phase = .Main1 ∨ g.phase = .Main2
      · have other_point : h.priority_point = none := e.priority_point.symm.trans point
        have left_eq : left = DeploymentMenus.menu g := by
          rcases main with phase | phase <;> simpa [InterfaceMenu.Menu,outcome,point,phase] using lm
        have right_eq : right = DeploymentMenus.menu h := by
          rcases main with phase | phase <;> simp [InterfaceMenu.Menu,other,other_point,← e.phase,phase] at rm <;> exact rm
        rw [left_eq,right_eq]
        exact main_menu e hg
      · have not_priority : ¬InteractionInvariant.HasPriority g := by
          simpa [InteractionInvariant.HasPriority,point] using main
        have same := InterfaceMenu.unique (closed_menu_transport e point not_priority lm) rm
        rw [same]

end ManaView
