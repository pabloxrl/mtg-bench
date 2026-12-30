import SharedInterfaceUnique
import InterfaceInformation

open Aeneas Aeneas.Std mtg_engine
namespace SharedInterfaceInformation
open InterfaceInformation

theorem menu_transport {v g h} (e : Same v g h) (hv : v = g.actor)
    {actions} (hm : SharedInterfaceMenu.Menu g actions) : SharedInterfaceMenu.Menu h actions := by
  have ha := e.actor
  have hb : ∀ p, (TwoDeck.atPlayer g.seats p).board = (TwoDeck.atPlayer h.seats p).board := by
    intro p; cases p
    · exact e.boards .One
    · exact e.boards .Two
  have hh : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand =
      (TwoDeck.atPlayer h.seats (TwoDeck.player h.actor)).hand := by
    simpa [TurnCleanup.seatAt,InteractionCleanup.seatAt,hv,ha] using e.hand
  have hn : (DeploymentAPI.seat g).hand.length = (DeploymentAPI.seat h).hand.length := by
    simpa only [DeploymentAPI.seat_at] using congrArg alloc.vec.Vec.length hh
  have hhand : (DeploymentAPI.seat g).hand = (DeploymentAPI.seat h).hand := by
    simpa only [DeploymentAPI.seat_at] using hh
  have actorHand : (InteractionActivation.seat g).hand = (InteractionActivation.seat h).hand := by
    cases hg : g.actor <;> have hh' := ha.symm.trans hg
    all_goals simpa [InteractionActivation.seat,OpeningTransition.actorIndex,
      DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,hg,hh'] using hhand
  have timing : InteractionGameCastMenu.sorcery g = InteractionGameCastMenu.sorcery h := by
    simp only [InteractionGameCastMenu.sorcery,e.point,e.actor,e.priority,e.stack,e.phase]
  have targets : InteractionTargetPool.targets g = InteractionTargetPool.targets h := by
    have b0 := hb .one
    have b1 := hb .two
    unfold InteractionTargetPool.targets
    change g.seats[0].board = h.seats[0].board at b0
    change g.seats[1].board = h.seats[1].board at b1
    rw [b0,b1]
  have casts : SharedGameMenu.casts g = SharedGameMenu.casts h := by
    simp only [SharedGameMenu.casts,actorHand,InteractionActivation.pool,
      e.mana,e.actor,timing,targets]
  have mana : InteractionManaMenu.menu (InteractionActivation.pool g)
      (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val =
      InteractionManaMenu.menu (InteractionActivation.pool h)
      (TwoDeck.atPlayer h.seats (TwoDeck.player h.actor)).board.val := by
    simp only [InteractionActivation.pool,e.mana,e.actor,hb]
  have found : ∀ id, SpellTargets.found g id = SpellTargets.found h id := by
    intro id
    have b0 := hb .one
    have b1 := hb .two
    change g.seats[0].board = h.seats[0].board at b0
    change g.seats[1].board = h.seats[1].board at b1
    simp only [SpellTargets.found,b0,b1]
  have targetLegal : ∀ filter target, SpellTargets.legal g filter target = SpellTargets.legal h filter target := by
    intro filter target
    cases target <;> simp only [SpellTargets.legal,found]
  have targetChoices : ∀ choices targets, SpellTargets.choicesLegal g choices targets = SpellTargets.choicesLegal h choices targets := by
    intro choices targets
    cases choices <;> cases targets <;> simp only [SpellTargets.choicesLegal,targetLegal]
  have filter : SharedActionFilter.legal g = SharedActionFilter.legal h := by
    funext action
    cases action <;> simp only [SharedActionFilter.legal,actorHand,targetChoices]
  have accepted : ∀ effect, ActivatedMenu.accepted g effect = ActivatedMenu.accepted h effect := by
    intro effect
    funext selected
    cases effect <;> simp only [ActivatedMenu.accepted,targetChoices]
  have actorBoard : (InteractionActivation.seat g).board = (InteractionActivation.seat h).board := by
    simpa only [← InteractionInventory.actor_seat,e.actor] using hb (TwoDeck.player g.actor)
  have activations :
      (InteractionActivation.seat g).board.val.flatMap
        (SharedActivatedOuter.sourceActions g (InteractionActivation.pool g) (InteractionTargetPool.targets g)) =
      (InteractionActivation.seat h).board.val.flatMap
        (SharedActivatedOuter.sourceActions h (InteractionActivation.pool h) (InteractionTargetPool.targets h)) := by
    rw [actorBoard]
    congr 1
    funext source
    have perPayment : ∀ definition pool targets,
        SharedActivatedPerSource.perPayment g source definition pool targets =
        SharedActivatedPerSource.perPayment h source definition pool targets := by
      intro definition pool targets
      funext payment
      cases effect : definition.effect <;>
        simp [SharedActivatedPerSource.perPayment,effect,SharedActivatedPayments.programActions,accepted]
    simp only [SharedActivatedOuter.sourceActions,SharedActivatedPerSource.menu,perPayment,
      InteractionActivation.pool,e.mana,e.actor,targets]
  have main : SharedMainMenu.menu g = SharedMainMenu.menu h := by
    simp only [SharedMainMenu.menu,SharedMainMenu.menu,timing,actorHand,e.land,casts,mana,filter,activations]
  have priority : SharedGameMenu.priority g = SharedGameMenu.priority h := by
    have mana' := mana
    simp only [InteractionInventory.actor_seat] at mana'
    simp only [SharedGameMenu.priority,mana',casts,filter,activations]
  have hd : ∀ c, AdvancedPending.pending g c = AdvancedPending.pending h c := by
    intro c
    simp only [AdvancedPending.pending,AdvancedSurvivors.board,AdvancedParticipation.eligible,e.first_step,e.early,e.active,hb]
  have ht : ∀ source, SharedGrant.available g source = SharedGrant.available h source := by
    intro source
    have hg := e.graveyards g.active
    change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).graveyard =
      (TwoDeck.atPlayer h.seats (TwoDeck.player g.active)).graveyard at hg
    simp only [SharedGrant.available,← e.active,hb,hg]
  have choices : ∀ c, SharedDamageMenu.choices g c = SharedDamageMenu.choices h c := by
    intro c
    have hl : ∀ source, SharedTrample.lethalAt g c source = SharedTrample.lethalAt h c source := by
      intro source
      funext j
      simp only [SharedTrample.lethalAt,AdvancedSurvivors.board,e.active,hb]
    simp only [SharedDamageMenu.choices,SharedTrample.permitted,SharedTrample.allLethal,
      hl,ht,AdvancedSurvivors.board,e.active,hb]
    rfl
  have next : ∀ i, AdvancedPending.Next g i → AdvancedPending.Next h i := by
    intro i hi
    cases i with
    | none =>
      intro c hc
      rw [← hd]
      exact hi c (by simpa [e.combat] using hc)
    | some i =>
      obtain ⟨hbnd,c,hc,hp,hfirst⟩ := hi
      refine ⟨by simpa [e.combat] using hbnd,c,by simpa [e.combat] using hc,by simpa [hd] using hp,?_⟩
      intro j hj d he
      rw [← hd]
      exact hfirst j hj d (by simpa [e.combat] using he)
  have targetChoiceFunctions : ∀ choices, SpellTargets.choicesLegal g choices = SpellTargets.choicesLegal h choices :=
    fun choices => funext (targetChoices choices)
  have triggers : SharedTriggerOrdered.actions g g.actor = SharedTriggerOrdered.actions h h.actor := by
    simp only [SharedTriggerOrdered.actions,SharedTriggerOrdered.entries,e.triggers,targets]
    congr 1
    congr 1
    funext n
    simp only [SharedTriggerOrdered.entry,e.triggers,e.actor,SharedTriggerSelections.choices,targetChoiceFunctions]
    rfl
  have ordinary : SharedLegalMenu.menu g = SharedLegalMenu.menu h := by
    simp only [SharedLegalMenu.menu,e.point,priority,main]
  unfold SharedInterfaceMenu.Menu at hm ⊢
  rw [← e.outcome,← e.phase,← e.point,← e.triggers]
  by_cases terminal : g.outcome.isSome = true
  · simpa [terminal] using hm
  simp only [terminal,ite_false] at hm ⊢
  by_cases pending : TriggerOrder.owner g.triggers ≠ none
  · simpa [pending,triggers] using hm
  simp only [pending,ite_false] at hm ⊢
  by_cases point : g.priority_point.isSome = true
  · simpa only [point,↓reduceIte,ordinary] using hm
  simp only [point,↓reduceIte] at hm ⊢
  cases hp : g.phase <;> simp only [hp] at hm ⊢
  · simpa [e.mulligans,ha] using hm
  · simpa [hhand] using hm
  · simpa [ordinary] using hm
  · simpa [SharedAttackAPI.attackMenu,e.combat,ha,hb] using hm
  · simpa [SharedBlockAPI.blockMenu,e.combat,e.active,ha,hb] using hm
  · rcases hm with ⟨hi,he⟩ | ⟨i,c,hi,hc,he⟩
    · exact Or.inl ⟨next none hi,he⟩
    · exact Or.inr ⟨i,c,next (some i) hi,by simpa [e.combat] using hc,by simpa only [choices] using he⟩
  · simpa [ordinary] using hm
  · simpa [hhand] using hm

#print axioms menu_transport
end SharedInterfaceInformation
