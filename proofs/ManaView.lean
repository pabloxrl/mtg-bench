import ManaObservation

open Aeneas Aeneas.Std mtg_engine
namespace ManaView
open ManaObservation

/-- Full state agreement except interchangeable basic-land tap identities.
The resource budget is retained separately by Equivalent. -/
structure Same (g h : Game) : Prop where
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
  boards : ∀ p, Equivalent (ManaGame.boardAt g p) (ManaGame.boardAt h p)

theorem hand_color {decks g} (h : DeploymentInvariant.Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (c : cards.Card) (hc : c ∈ (DeploymentAPI.seat g).hand.val) :
    ManaChoices.Monocolor (ManaGame.boardAt g g.active) (Mana.facts c).color := by
  have d := DeploymentInvariant.domain h hp ho
  have hcolor : (Mana.facts c).color =
      TwoDeck.deckColor (decks (TwoDeck.player g.active)) := by
    apply DeploymentInvariant.deck_color
    apply (h.valid.1 (TwoDeck.player g.active)).1.mem_iff.mp
    simp only [TwoDeck.abstract,TwoDeck.allCards,TwoDeck.seat,List.mem_append]
    apply Or.inl
    apply Or.inl
    apply Or.inl
    apply List.mem_map.mpr
    exact ⟨c,by simpa [← d.actor] using hc,rfl⟩
  rw [hcolor]
  exact DeploymentInvariant.monocolor h

theorem main_menu {decks g h} (e : Same g h) (hg : DeploymentInvariant.Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none) :
    DeploymentMenus.menu g = DeploymentMenus.menu h := by
  have hh : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
    rw [← DeploymentAPI.seat_at g,← DeploymentAPI.seat_at h,← e.actor]
    exact e.hand g.actor
  have hchoice : DeploymentMenus.choices g (DeploymentAPI.seat g) =
      DeploymentMenus.choices h (DeploymentAPI.seat h) := by
    funext i
    unfold DeploymentMenus.choices
    rw [← hh,← e.land]
    cases hc : (DeploymentAPI.seat g).hand.val[i]? with
    | none => rfl
    | some c =>
      have hm := hand_color hg hp ho c (List.mem_of_getElem? hc)
      have hb := e.boards g.active
      have hm' := monocolor_transport hb (Mana.facts c).color hm
      have he := payable_equal hb c hm hm'
      have pay : (Mana.paymentSpec (ManaGame.boardAt g g.active) c).isSome =
          (Mana.paymentSpec (ManaGame.boardAt h g.active) c).isSome := by
        have iff := (Mana.payment_iff (ManaGame.boardAt g g.active) c).trans
          (he.trans (Mana.payment_iff (ManaGame.boardAt h g.active) c).symm)
        cases ha : (Mana.paymentSpec (ManaGame.boardAt g g.active) c).isSome <;>
          cases hb : (Mana.paymentSpec (ManaGame.boardAt h g.active) c).isSome <;> simp_all
      change (if c.val = 0 ∨ c.val = 7 ∨ c.val = 19 then _ else
        if (Mana.paymentSpec (ManaGame.boardAt g g.active) c).isSome then _ else _) = _
      rw [pay]
      simp only [ManaGame.boardAt,TurnCleanup.seatAt,e.active]
  simp only [DeploymentMenus.menu,DeploymentMenus.menuPrefix,DeploymentAPI.seat_at,hchoice,hh]

theorem menu_transport {decks g h} (e : Same g h) (hg : DeploymentInvariant.Inv decks g)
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
    change (_ ∧ _ < power (ManaGame.boardAt g g.active) c.attacker) ↔
      (_ ∧ _ < power (ManaGame.boardAt h h.active) c.attacker)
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
    · exact hm.trans (main_menu e hg (Or.inl hp) ho)
    · exact hm.trans ha
    · exact hm.trans hb
    · rcases hm with ⟨hi,he⟩ | ⟨i,c,hi,hc,he⟩
      · exact Or.inl ⟨next none hi,he⟩
      · exact Or.inr ⟨i,c,next (some i) hi,by simpa [e.combat] using hc,he⟩
    · exact hm.trans (main_menu e hg (Or.inr hp) ho)
    · simpa only [hh] using hm

/-- Actual menus, including damage assignments and non-main phases, depend on
resource budgets but not on the identities of equal-cost tapped basic lands. -/
theorem actual_menus {decks decks' g h} (e : Same g h)
    (hg : DeploymentInvariant.Inv decks g) (hh : DeploymentInvariant.Inv decks' h) :
    Game.legal_actions g = Game.legal_actions h := by
  obtain ⟨a,ha,hma⟩ := InterfaceClone.returns (InterfaceMenu.total hg)
  obtain ⟨b,hb,hmb⟩ := InterfaceClone.returns (InterfaceMenu.total hh)
  have he := InterfaceInformation.menu_unique (menu_transport e hg hma) hmb
  have hab : a = b := by apply alloc.vec.Vec.ext; exact he
  rw [ha,hb,hab]

def vector (v : alloc.vec.Vec Permanent) : alloc.vec.Vec Permanent :=
  alloc.vec.Vec.from (board v.val) (by simpa [board] using v.property)

/-- The quotient keeps the full authorized observation and legal menu, erasing
only basic-land tap identities and retaining both exact availability budgets. -/
def project (o : Observation) : Observation × Nat × Nat :=
  ({o with boards := Array.make 2#usize [vector o.boards.val[0],vector o.boards.val[1]]},
    ManaGame.ready o.boards.val[0].val,ManaGame.ready o.boards.val[1].val)

theorem view_equal {g h} (e : Same g h) (viewer : Player) (actions : alloc.vec.Vec Action) :
    project (InterfaceObserve.view g viewer actions) = project (InterfaceObserve.view h viewer actions) := by
  have hb : ∀ p, vector (TurnCleanup.seatAt g p).board = vector (TurnCleanup.seatAt h p).board := by
    intro p
    apply alloc.vec.Vec.ext
    simp only [vector,alloc.vec.Vec.from_val]
    exact (e.boards p).1
  have hr : ∀ p, ManaGame.ready (TurnCleanup.seatAt g p).board.val = ManaGame.ready (TurnCleanup.seatAt h p).board.val := by
    intro p; exact (e.boards p).2
  simp only [project,InterfaceObserve.view,e.actor,e.active,e.turn,e.phase,e.life,e.hand,
    e.library,e.graveyard,e.combat,e.mulligans,e.declarations,e.kept,e.outcome,
    Array.make_val,List.getElem_cons_zero,List.getElem_cons_succ,hb,hr]

/-- Actual observations have equal projections whenever reachable states differ
only by equal-budget choices among interchangeable lands. -/
theorem observations {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h) (viewer : Player) :
    (do let o ← Game.observe g viewer; .ok (project o)) =
      (do let o ← Game.observe h viewer; .ok (project o)) := by
  obtain ⟨o,ho,actions,hmenu,hview⟩ := InterfaceClone.returns (Composition.observation_refines hg viewer)
  obtain ⟨o',ho',actions',hmenu',hview'⟩ := InterfaceClone.returns (Composition.observation_refines hh viewer)
  have he : actions = actions' := by
    apply alloc.vec.Vec.ext
    by_cases hv : viewer = g.actor
    · have hv' : viewer = h.actor := hv.trans e.actor
      simp only [hv,↓reduceIte] at hmenu
      simp only [hv',↓reduceIte] at hmenu'
      exact InterfaceInformation.menu_unique (menu_transport e hg.state.toInv hmenu) hmenu'
    · have hv' : viewer ≠ h.actor := by simpa only [e.actor] using hv
      simp only [hv,↓reduceIte] at hmenu
      simp only [hv',↓reduceIte] at hmenu'
      exact hmenu.trans hmenu'.symm
  rw [ho,ho']
  simp only [bind_tc_eq,bind_ok,hview,hview',he]
  rw [view_equal e]

/-- Both validity domains originate in real constructors and histories. The
caller states only the observation relation to be compared, not invariants. -/
theorem initialized (seed seed' : U64) (decks decks' : Array cards.Deck 2#usize)
    (xs ys : List (Player × Action)) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial xs
        let initial' ← Game.new seed' decks'
        let h ← InterfaceReplay.replay initial' ys
        .ok (g,h)) ⦃ r => Same r.1 r.2 →
      Game.legal_actions r.1 = Game.legal_actions r.2 ∧
      ∀ viewer, (do let o ← Game.observe r.1 viewer; .ok (project o)) =
        (do let o ← Game.observe r.2 viewer; .ok (project o)) ⦄ := by
  step with Composition.initial_refines seed decks as ⟨initial,hi,hinit⟩
  step with Composition.history_refines hinit xs as ⟨g,hg,hvalid⟩
  step with Composition.initial_refines seed' decks' as ⟨initial',hi',hinit'⟩
  step with Composition.history_refines hinit' ys as ⟨h,hh,hvalid'⟩
  intro he
  exact ⟨actual_menus he hvalid.state.toInv hvalid'.state.toInv,observations he hvalid hvalid'⟩

end ManaView
