import ManaBisim

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrder
open ManaObservation ManaGame

/-- Wasting mana can remove future casts. The correct reverse simulation uses
budget inclusion, not equality of menus or erased public observations. -/
def Covers (a b : List Permanent) : Prop := board a = board b ∧ ready a ≤ ready b

theorem of_equivalent {a b} (h : Equivalent a b) : Covers a b := ⟨h.1,Nat.le_of_eq h.2⟩

theorem mono_color {a b} (h : Covers a b) (c : cards.Color)
    (ha : ManaChoices.Monocolor a c) : ManaChoices.Monocolor b c := by
  apply (monocolor_board b c).mp
  rw [← h.1]
  exact (monocolor_board a c).mpr ha

theorem affordable {a b} (h : Covers a b) (c : cards.Card)
    (hm : ManaChoices.Monocolor a (Mana.facts c).color)
    (hp : Mana.Payable a c) : Mana.Payable b c := by
  rw [payable_budget b c (mono_color h _ hm)]
  exact Nat.le_trans ((payable_budget a c hm).mp hp) h.2

theorem combat {a b} (h : Covers a b) (ab : List Permanent) (cs : List Combat) :
    CombatMenus.attacks cs a = CombatMenus.attacks cs b ∧
      CombatMenus.blocks ab cs a = CombatMenus.blocks ab cs b := by
  rw [← (combat_menus a ab cs).1,← (combat_menus b ab cs).1,
    ← (combat_menus a ab cs).2,← (combat_menus b ab cs).2,h.1]
  exact ⟨rfl,rfl⟩

theorem power {a b} (h : Covers a b) (id : U8) :
    ManaObservation.power a id = ManaObservation.power b id := by
  rw [← power_board a,← power_board b,h.1]

theorem paid {a b : List Permanent} {xs ys : List Nat} (h : Covers a b)
    (hx : xs.Nodup) (hy : ys.Nodup) (hlen : xs.length = ys.length)
    (hex : ∀ i ∈ xs, i < a.length ∧ Mana.availableAt a i = true)
    (hey : ∀ i ∈ ys, i < b.length ∧ Mana.availableAt b i = true) :
    Covers (Deployment.tapped a xs) (Deployment.tapped b ys) := by
  constructor
  · rw [tapped_board a xs hex,tapped_board b ys hey,h.1]
  · rw [ready_tapped a xs hx hex,ready_tapped b ys hy hey,hlen]
    exact Nat.sub_le_sub_right h.2 _

/-- Extra activations that are subsequently wasted may consume more lands than
canonical payment, but cannot enable a continuation unavailable canonically. -/
theorem spent {a b : List Permanent} {xs ys : List Nat} (h : Covers a b)
    (hx : xs.Nodup) (hy : ys.Nodup) (hlen : ys.length ≤ xs.length)
    (hex : ∀ i ∈ xs, i < a.length ∧ Mana.availableAt a i = true)
    (hey : ∀ i ∈ ys, i < b.length ∧ Mana.availableAt b i = true) :
    Covers (Deployment.tapped a xs) (Deployment.tapped b ys) := by
  constructor
  · rw [tapped_board a xs hex,tapped_board b ys hey,h.1]
  · rw [ready_tapped a xs hx hex,ready_tapped b ys hy hey]
    have hready := h.2
    omega

theorem append {a b} (h : Covers a b) (p : Permanent) : Covers (a ++ [p]) (b ++ [p]) := by
  constructor
  · simp only [board,List.map_append]
    exact congrArg (· ++ board [p]) h.1
  · rw [ready_append,ready_append]; exact Nat.add_le_add_right h.2 _

theorem survivors {a b} (h : Covers a b) :
    Covers (CombatDeaths.survivors a) (CombatDeaths.survivors b) ∧
      CombatDeaths.deaths a = CombatDeaths.deaths b := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [survivors_board,survivors_board,h.1]
  · rw [ready_survivors,ready_survivors]; exact h.2
  · rw [← deaths_board a,← deaths_board b,h.1]

theorem clear {a b} (h : Covers a b) :
    Covers (a.map TurnSeats.cleared) (b.map TurnSeats.cleared) := by
  constructor
  · have he := congrArg (List.map TurnSeats.cleared) h.1
    simp only [board,List.map_map,Function.comp_def,clear_permanent]
    simpa only [board,List.map_map,Function.comp_def] using he
  · rw [ready_cleared,ready_cleared]; exact h.2

/-- Untap removes any difference caused by earlier waste. -/
theorem untap {a b} (h : Covers a b) :
    Equivalent (a.map TurnSeats.ready) (b.map TurnSeats.ready) := by
  constructor
  · have he := congrArg (List.map TurnSeats.ready) h.1
    simp only [board,List.map_map,Function.comp_def,untap_permanent]
    simpa only [board,List.map_map,Function.comp_def] using he
  · rw [ready_untapped,ready_untapped,← land_count a,← land_count b,h.1]

structure State (g h : Game) : Prop where
  actor : g.actor = h.actor
  active : g.active = h.active
  turn : g.turn = h.turn
  phase : g.phase = h.phase
  rng : g.rng = h.rng
  nextId : g.next_id = h.next_id
  land : g.land_played = h.land_played
  combat : g.combat = h.combat
  kept : g.kept = h.kept
  declarations : g.declarations = h.declarations
  mulligans : g.mulligans = h.mulligans
  bottom : g.bottom = h.bottom
  outcome : g.outcome = h.outcome
  life : ∀ p, (TurnCleanup.seatAt g p).life = (TurnCleanup.seatAt h p).life
  hand : ∀ p, (TurnCleanup.seatAt g p).hand = (TurnCleanup.seatAt h p).hand
  library : ∀ p, (TurnCleanup.seatAt g p).library = (TurnCleanup.seatAt h p).library
  graveyard : ∀ p, (TurnCleanup.seatAt g p).graveyard = (TurnCleanup.seatAt h p).graveyard
  boards : ∀ p, Covers (ManaGame.boardAt g p) (ManaGame.boardAt h p)

theorem main_menu {decks g h} (e : State g h) (hg : DeploymentInvariant.Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none) :
    DeploymentMenus.menu g ⊆ DeploymentMenus.menu h := by
  have hh : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
    rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
    exact e.hand g.actor
  have hchoice : ∀ i, DeploymentMenus.choices g (DeploymentAPI.seat g) i ⊆
      DeploymentMenus.choices h (DeploymentAPI.seat h) i := by
    intro i
    unfold DeploymentMenus.choices
    rw [← hh,← e.land]
    cases hc : (DeploymentAPI.seat g).hand.val[i]? with
    | none => exact List.Subset.refl _
    | some c =>
      have hm := ManaView.hand_color hg hp ho c (List.mem_of_getElem? hc)
      have hb := e.boards g.active
      by_cases hl : c.val = 0 ∨ c.val = 7 ∨ c.val = 19
      · simp only [hl,↓reduceIte]; exact List.Subset.refl _
      · simp only [hl,↓reduceIte]
        change (if (Mana.paymentSpec (boardAt g g.active) c).isSome then _ else _) ⊆ _
        by_cases pay : (Mana.paymentSpec (boardAt g g.active) c).isSome = true
        · have pay' := (Mana.payment_iff (boardAt h g.active) c).mpr
            (affordable hb c hm ((Mana.payment_iff (boardAt g g.active) c).mp pay))
          simp only [pay,↓reduceIte]
          rw [e.active] at pay'
          change (Mana.paymentSpec (TwoDeck.atPlayer h.seats (TwoDeck.player h.active)).board.val c).isSome = true at pay'
          simpa only [pay',↓reduceIte] using
            (List.Subset.refl [Action.Cast (OpeningActions.index i)])
        · simp only [pay,Bool.false_eq_true,↓reduceIte,List.nil_subset]
  intro a ha
  simp only [DeploymentMenus.menu,DeploymentMenus.menuPrefix,DeploymentAPI.seat_at] at ha ⊢
  rcases List.mem_append.mp ha with ha | ha
  · apply List.mem_append_left
    obtain ⟨i,hi,hia⟩ := List.mem_flatMap.mp ha
    apply List.mem_flatMap.mpr
    exact ⟨i,by simpa only [hh] using hi,hchoice i hia⟩
  · exact List.mem_append_right _ ha

theorem other_menu {decks g h} (e : State g h) (hg : DeploymentInvariant.Inv decks g)
    (hn : g.phase ≠ .Main1 ∧ g.phase ≠ .Main2)
    {actions} (hm : InterfaceMenu.Menu g actions) : InterfaceMenu.Menu h actions := by
  have hh : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
    rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
    exact e.hand g.actor
  have ha : CombatAPI.attackMenu g = CombatAPI.attackMenu h := by
    have he := (combat (e.boards g.actor) (ManaGame.boardAt g g.active) g.combat.val).1
    unfold CombatAPI.attackMenu
    change CombatMenus.attacks g.combat.val (ManaGame.boardAt g g.actor) ++ _ =
      CombatMenus.attacks h.combat.val (ManaGame.boardAt h h.actor) ++ _
    rw [← e.actor,← e.combat,he]
  have hb : CombatAPI.blockMenu g = CombatAPI.blockMenu h := by
    have he := (combat (e.boards g.actor) (ManaGame.boardAt g g.active) g.combat.val).2
    unfold CombatAPI.blockMenu
    change CombatMenus.blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (ManaGame.boardAt g g.actor) ++ _ =
      CombatMenus.blocks (TwoDeck.atPlayer h.seats (TwoDeck.player h.active)).board.val h.combat.val (ManaGame.boardAt h h.actor) ++ _
    have hab := ManaObservation.blocks_attackers (e.boards g.active).1 g.combat.val (ManaGame.boardAt h g.actor)
    change CombatMenus.blocks (ManaGame.boardAt g g.active) g.combat.val (ManaGame.boardAt g g.actor) ++ _ =
      CombatMenus.blocks (ManaGame.boardAt h h.active) h.combat.val (ManaGame.boardAt h h.actor) ++ _
    rw [← e.actor,← e.active,← e.combat,he,hab]
  have hd : ∀ c, CombatPending.Pending g c ↔ CombatPending.Pending h c := by
    intro c
    have he := power (e.boards g.active) c.attacker
    unfold CombatPending.Pending
    change (_ ∧ _ < ManaObservation.power (ManaGame.boardAt g g.active) c.attacker) ↔
      (_ ∧ _ < ManaObservation.power (ManaGame.boardAt h h.active) c.attacker)
    rw [← e.active,he]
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
  rw [← e.outcome,← e.phase]
  cases ho : g.outcome with
  | some o => simpa only [ho,Option.isSome_some,↓reduceIte] using hm
  | none =>
    simp only [ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hm ⊢
    cases hp : g.phase <;> simp only [hp] at hm ⊢
    · simpa only [e.mulligans,e.actor] using hm
    · simpa only [hh] using hm
    · exact False.elim (hn.1 hp)
    · exact hm.trans ha
    · exact hm.trans hb
    · rcases hm with ⟨hi,he⟩ | ⟨i,c,hi,hc,he⟩
      · exact Or.inl ⟨next none hi,he⟩
      · exact Or.inr ⟨i,c,next (some i) hi,by simpa [e.combat] using hc,he⟩
    · exact False.elim (hn.2 hp)
    · simpa only [hh] using hm

theorem menu {decks g h} (e : State g h) (hg : DeploymentInvariant.Inv decks g)
    {actions} (hm : InterfaceMenu.Menu g actions) :
    ∃ actions', InterfaceMenu.Menu h actions' ∧ actions ⊆ actions' := by
  by_cases hp : g.phase = .Main1 ∨ g.phase = .Main2
  · cases ho : g.outcome with
    | some outcome =>
      have he : actions = [] := by simpa [InterfaceMenu.Menu,ho] using hm
      refine ⟨[],?_,by simp [he]⟩
      simp [InterfaceMenu.Menu,← e.outcome,ho]
    | none =>
      have he : actions = DeploymentMenus.menu g := by
        rcases hp with hp | hp <;> simpa [InterfaceMenu.Menu,ho,hp] using hm
      refine ⟨DeploymentMenus.menu h,?_,?_⟩
      · rcases hp with hp | hp <;> simp [InterfaceMenu.Menu,← e.outcome,← e.phase,ho,hp]
      · rw [he]; exact main_menu e hg hp ho
  · exact ⟨actions,other_menu e hg (by tauto) hm,List.Subset.refl _⟩

theorem legal {decks g h p a} (e : State g h) (hg : DeploymentInvariant.Inv decks g)
    (hl : InterfaceAPI.Legal g p a) : InterfaceAPI.Legal h p a := by
  obtain ⟨ho,hp,actions,hm,ha⟩ := hl
  obtain ⟨actions',hm',hsub⟩ := menu e hg hm
  exact ⟨by simpa only [e.outcome] using ho,hp.trans e.actor,actions',hm',hsub ha⟩

end ManaOrder
