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

  first_step : g.first_damage_step = h.first_damage_step
  early : g.early_participants = h.early_participants

theorem find_board (ps : List Permanent) (target : U8) :
    (board ps).find? (fun p => p.id == target) =
      (ps.find? (fun p => p.id == target)).map permanent := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [board,List.map_cons,List.find?_cons,ManaObservation.id]
    split <;> simp_all

theorem lookup_equal {g h} (e : Same g h) (player : Player) (target : U8) :
    ((ManaGame.boardAt g player).find? (fun p => p.id == target)).map permanent =
    ((ManaGame.boardAt h player).find? (fun p => p.id == target)).map permanent := by
  rw [← find_board,← find_board,(e.boards player).1]

theorem eligible_project (g : Game) (p : Permanent) :
    AdvancedParticipation.eligible g (permanent p) = AdvancedParticipation.eligible g p := by
  simp [AdvancedParticipation.eligible]

theorem eligible_equal {g h} (e : Same g h) (c : Combat) :
    (∃ p ∈ ManaGame.boardAt g g.active, p.id = c.attacker ∧ AdvancedParticipation.eligible g p = true) ↔
    (∃ p ∈ ManaGame.boardAt h h.active, p.id = c.attacker ∧ AdvancedParticipation.eligible h p = true) := by
  have project (ps : List Permanent) (game : Game) :
      (∃ p ∈ board ps, p.id = c.attacker ∧ AdvancedParticipation.eligible game p = true) ↔
      (∃ p ∈ ps, p.id = c.attacker ∧ AdvancedParticipation.eligible game p = true) := by
    simp only [board,List.mem_map,exists_exists_and_eq_and,ManaObservation.id,eligible_project]
  rw [← project (ManaGame.boardAt g g.active) g,← project (ManaGame.boardAt h h.active) h,← e.active,(e.boards g.active).1]
  simp only [AdvancedParticipation.eligible,e.first_step,e.early]

theorem option_default (o : Option Permanent) (f : Permanent → Bool) :
    (o.map f).getD false = (match o with | none => false | some p => f p) := by
  cases o <;> rfl

theorem lethal_equal {g h} (e : Same g h) (c : Combat) (source : cards.Card) (j : Nat) :
    AdvancedTrample.lethalAt g c source j = AdvancedTrample.lethalAt h c source j := by
  have he := lookup_equal e (Foundation.other g.active) (c.blockers.val[j]!)
  have he' := congrArg (fun o => o.map (fun p => AdvancedKeywords.lethalAllocation
    (TwoDeck.deathtouch source.val) (TwoDeck.toughness p.card.val) p.damage.val
    (c.assigned.val[j]!).val)) he
  simp only [Option.map_map,Function.comp_def,card,damage] at he'
  unfold AdvancedTrample.lethalAt
  rw [← e.active]
  have result := congrArg (fun o : Option Bool => o.getD false) he'
  simp only [ManaGame.boardAt,TurnCleanup.seatAt,AdvancedSurvivors.board] at result ⊢
  cases hg : (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == c.blockers.val[j]!) <;>
    cases hh : (TwoDeck.atPlayer h.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == c.blockers.val[j]!) <;>
    simpa only [hg,hh,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] using result

theorem trample_equal {g h} (e : Same g h) (source : cards.Card) :
    AdvancedGrant.available g source = AdvancedGrant.available h source := by
  have hb := congrArg (fun ps : List Permanent => ps.any (fun p => p.card.val == 0)) (e.boards g.active).1
  simp only [board,List.any_map,Function.comp_def,card] at hb
  have hg := e.graveyard g.active
  unfold AdvancedGrant.available
  rw [← e.active]
  change (_ || ((TurnCleanup.seatAt g g.active).graveyard.val.any _ && (ManaGame.boardAt g g.active).any _)) =
    (_ || ((TurnCleanup.seatAt h g.active).graveyard.val.any _ && (ManaGame.boardAt h g.active).any _))
  rw [hg,hb]

theorem permitted_equal {g h} (e : Same g h) (c : Combat) :
    AdvancedTrample.permitted g c = AdvancedTrample.permitted h c := by
  have hall : ∀ source n, AdvancedTrample.allLethal g c source n = AdvancedTrample.allLethal h c source n := by
    intros; unfold AdvancedTrample.allLethal
    congr 1; funext j; exact lethal_equal e c _ j
  have he := lookup_equal e g.active c.attacker
  have he' := congrArg (fun o => o.map (fun p => AdvancedGrant.available g p.card &&
    AdvancedTrample.allLethal g c p.card c.blockers.length)) he
  simp only [Option.map_map,Function.comp_def,card] at he'
  unfold AdvancedTrample.permitted
  rw [← e.active]
  have result := congrArg (fun o : Option Bool => o.getD false) he'
  simp only [ManaGame.boardAt,TurnCleanup.seatAt,AdvancedSurvivors.board,hall,trample_equal e] at result ⊢
  cases hg : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) <;>
    cases hh : (TwoDeck.atPlayer h.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) <;>
    simpa only [hg,hh,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] using result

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
      · exact Or.inr ⟨i,c,next (some i) hi,by simpa [e.combat] using hc,he.trans (by simp only [AdvancedMenus.choices,permitted_equal e c])⟩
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
    e.library,e.graveyard,e.combat,e.mulligans,e.declarations,e.kept,e.outcome,e.first_step,e.early,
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
