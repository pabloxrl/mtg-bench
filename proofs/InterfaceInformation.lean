import InterfaceMenu

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceInformation

/-- Authorized information includes the land allowance and incremental combat
    decisions. It excludes RNG, opponent hand identities, and both library orders.
    Counts, public declarations, own hand and ordered public zones remain visible. -/
structure Same (v : Player) (g h : Game) : Prop where
  actor : g.actor = h.actor
  active : g.active = h.active
  turn : g.turn = h.turn
  phase : g.phase = h.phase
  outcome : g.outcome = h.outcome
  land : g.land_played = h.land_played
  combat : g.combat = h.combat
  first_step : g.first_damage_step = h.first_damage_step
  early : g.early_participants = h.early_participants
  kept : g.kept = h.kept
  declarations : g.declarations = h.declarations
  mulligans : g.mulligans = h.mulligans
  life : ∀ p, (TurnCleanup.seatAt g p).life = (TurnCleanup.seatAt h p).life
  hand : (TurnCleanup.seatAt g v).hand = (TurnCleanup.seatAt h v).hand
  hand_sizes : ∀ p, (TurnCleanup.seatAt g p).hand.length = (TurnCleanup.seatAt h p).hand.length
  library_sizes : ∀ p, (TurnCleanup.seatAt g p).library.length = (TurnCleanup.seatAt h p).library.length
  boards : ∀ p, (TurnCleanup.seatAt g p).board = (TurnCleanup.seatAt h p).board
  graveyards : ∀ p, (TurnCleanup.seatAt g p).graveyard = (TurnCleanup.seatAt h p).graveyard

theorem next_unique {g : Game} {i j : Option Usize}
    (hi : CombatPending.Next g i) (hj : CombatPending.Next g j) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      obtain ⟨_,c,hc,hp,_⟩ := hj
      exact False.elim (hi c (List.mem_of_getElem? hc) hp)
  | some i =>
    cases j with
    | none =>
      obtain ⟨_,c,hc,hp,_⟩ := hi
      exact False.elim (hj c (List.mem_of_getElem? hc) hp)
    | some j =>
      obtain ⟨_,c,hc,hp,hfirst⟩ := hi
      obtain ⟨_,d,hd,hq,hsecond⟩ := hj
      have he : i.val = j.val := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hl | hl
        · exact hsecond i.val hl c hc hp
        · exact hfirst j.val hl d hd hq
      exact congrArg some (by scalar_tac)

theorem damage_unique {g : Game} {a b : List Action}
    (ha : CombatAssignMenu.Menu g a) (hb : CombatAssignMenu.Menu g b) : a = b := by
  rcases ha with ⟨hn,rfl⟩ | ⟨i,c,hi,hc,rfl⟩
  · rcases hb with ⟨_,rfl⟩ | ⟨j,d,hj,hd,rfl⟩
    · rfl
    · have he := next_unique hn hj; contradiction
  · rcases hb with ⟨hn,rfl⟩ | ⟨j,d,hj,hd,rfl⟩
    · have he := next_unique hi hn; contradiction
    · have he := Option.some.inj (next_unique hi hj)
      subst j
      have hcd := Option.some.inj (hc.symm.trans hd)
      subst d
      rfl

theorem menu_unique {g : Game} {a b : List Action}
    (ha : InterfaceMenu.Menu g a) (hb : InterfaceMenu.Menu g b) : a = b := by
  by_cases ho : g.outcome.isSome = true
  · simp only [InterfaceMenu.Menu,ho,↓reduceIte] at ha hb
    exact ha.trans hb.symm
  · simp only [InterfaceMenu.Menu,ho,↓reduceIte] at ha hb
    cases hp : g.phase <;> simp only [hp] at ha hb
    all_goals first | exact ha.trans hb.symm | exact damage_unique ha hb

theorem menu_transport {v g h} (e : Same v g h) (hv : v = g.actor)
    {actions} (hm : InterfaceMenu.Menu g actions) : InterfaceMenu.Menu h actions := by
  have ha := e.actor
  have hb : ∀ p, (TwoDeck.atPlayer g.seats p).board = (TwoDeck.atPlayer h.seats p).board := by
    intro p; cases p
    · exact e.boards .One
    · exact e.boards .Two
  have hh : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand =
      (TwoDeck.atPlayer h.seats (TwoDeck.player h.actor)).hand := by
    simpa [TurnCleanup.seatAt,hv,ha] using e.hand
  have hn : (DeploymentAPI.seat g).hand.length = (DeploymentAPI.seat h).hand.length := by
    simpa only [DeploymentAPI.seat_at] using congrArg alloc.vec.Vec.length hh
  have hhand : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
    simpa only [DeploymentAPI.seat_at] using hh
  have hchoice : DeploymentMenus.choices g (DeploymentAPI.seat g) =
      DeploymentMenus.choices h (DeploymentAPI.seat h) := by
    funext i
    unfold DeploymentMenus.choices
    rw [hhand,e.land]
    simp only [e.active,hb]
  have hd : ∀ c, CombatPending.Pending g c ↔ CombatPending.Pending h c := by
    intro c
    simp only [CombatPending.Pending,CombatPending.attackPower,CombatPending.board,AdvancedParticipation.eligible,e.first_step,e.early,e.active,hb]
  have ht : ∀ source, AdvancedGrant.available g source = AdvancedGrant.available h source := by
    intro source
    have hg := e.graveyards g.active
    change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).graveyard =
      (TwoDeck.atPlayer h.seats (TwoDeck.player g.active)).graveyard at hg
    simp only [AdvancedGrant.available,← e.active,hb,hg]
  have choices : ∀ c, AdvancedMenus.choices g c = AdvancedMenus.choices h c := by
    intro c
    have hl : ∀ source, AdvancedTrample.lethalAt g c source = AdvancedTrample.lethalAt h c source := by
      intro source
      funext j
      simp only [AdvancedTrample.lethalAt,AdvancedSurvivors.board,e.active,hb]
    simp only [AdvancedMenus.choices,AdvancedTrample.permitted,AdvancedTrample.allLethal,
      hl,ht,AdvancedSurvivors.board,e.active,hb]
    rfl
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
  split at hm <;> simp_all only [↓reduceIte]
  cases hp : g.phase <;> simp only [hp] at hm ⊢
  · simpa [e.mulligans,ha] using hm
  · simpa [hhand] using hm
  · simpa [DeploymentMenus.menu,DeploymentMenus.menuPrefix,hchoice,hhand] using hm
  · simpa [CombatAPI.attackMenu,e.combat,ha,hb] using hm
  · simpa [CombatAPI.blockMenu,e.combat,e.active,ha,hb] using hm
  · rcases hm with ⟨hi,he⟩ | ⟨i,c,hi,hc,he⟩
    · exact Or.inl ⟨next none hi,he⟩
    · exact Or.inr ⟨i,c,next (some i) hi,by simpa [e.combat] using hc,by simpa only [choices] using he⟩
  · simpa [DeploymentMenus.menu,DeploymentMenus.menuPrefix,hchoice,hhand] using hm
  · simpa [hhand] using hm

end InterfaceInformation
