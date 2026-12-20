import InterfaceSafety
import InterfaceClosed
import InteractionControlPriority

open Aeneas Aeneas.Std mtg_engine
namespace InterfacePreserve
open InterfaceSafety InterfaceClosed DeploymentAPI OpeningActions

def OpeningCondition (decks : Fin 2 → cards.Deck) (g : Game) : Prop :=
  (g.phase = .Mulligan ∨ g.phase = .Bottom) → g.outcome = none → OpeningInvariant.Inv decks g

theorem from_closed {decks g} (h : Closed g) : OpeningCondition decks g := by
  rintro (hp | hp) _
  · exact False.elim (h.1 hp)
  · exact False.elim (h.2 hp)

def Preserved (decks : Fin 2 → cards.Deck) (g : Game) : Prop :=
  InteractionControl.Compatible g ∧ OpeningCondition decks g

theorem from_result {decks g} (h : InteractionControlBoundaries.Result g) : Preserved decks g :=
  ⟨h.1,from_closed h.2⟩

theorem stage {decks g} (h : Domain decks g) (ho : g.outcome = none)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (a : Action) (ha : a ∈ actions) :
    Game.apply g g.actor a ⦃ r => Preserved decks r.2 ⦄ := by
  have hv := h.state
  have hh : (seat g).hand.length ≤ 40 := by
    simpa [TwoDeck.abstract,TwoDeck.seat,seat_at] using (hv.valid.1 (TwoDeck.player g.actor)).2.2.1
  by_cases hc : a = .Concede
  · subst a
    apply WP.spec_mono (TurnOutcomes.concede hv.toInv ho)
    rintro ⟨result,r⟩ ⟨_,rfl⟩
    exact ⟨⟨h.control.window,h.control.closed⟩,by simp [OpeningCondition]⟩
  by_cases priority : InteractionInvariant.HasPriority g
  · obtain ⟨actual,menu,specified⟩ := InterfaceClone.returns (InterfaceMenu.total hv.toInv)
    have same := InterfaceMenu.unique hm specified
    apply WP.spec_mono (InteractionControlPriority.accepted hv h.control.window priority ho actual menu a (same ▸ ha))
    exact fun _ hr => from_result hr
  have point : g.priority_point = none := by
    cases eq : g.priority_point with
    | none => rfl
    | some window => exact False.elim (priority (by simp [InteractionInvariant.HasPriority,eq]))
  unfold InterfaceMenu.Menu at hm
  simp only [ho,point,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hm
  cases hp : g.phase with
  | Mulligan =>
    have hop := h.opening (Or.inl hp) ho
    simp only [hp] at hm
    rw [hm] at ha
    have hk : a = .Keep ∨ a = .Mulligan := by
      split at ha <;> simp_all
    rcases hk with rfl | rfl
    · apply WP.spec_mono (TurnOpening.declaration hop hp false (by simp))
      rintro ⟨result,r⟩ ⟨_,hinv,_⟩; exact ⟨InteractionControl.opening hinv,fun _ _ => hinv⟩
    · have hl : (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7 := by
        have hx : (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7 := by
          split at ha <;> simp_all
        cases hact : g.actor <;> simpa [TwoDeck.atPlayer,TwoDeck.player,OpeningRound.get,
          OpeningTransition.actorFin,OpeningTransition.actorIndex,hact] using hx
      apply WP.spec_mono (TurnOpening.declaration hop hp true (by intros; exact hl))
      rintro ⟨result,r⟩ ⟨_,hinv,_⟩; exact ⟨InteractionControl.opening hinv,fun _ _ => hinv⟩
  | Bottom =>
    have hop := h.opening (Or.inr hp) ho
    simp only [hp] at hm
    rw [hm] at ha
    have hb : ∃ i : Usize, a = .Bottom i ∧ i.val < (seat g).hand.length := by
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha | ha
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp ha
        exact ⟨index i,he.symm,by rw [DeploymentMenus.index_nat i (by have := List.mem_range.mp hi; omega)]; exact List.mem_range.mp hi⟩
      · exact False.elim (hc ha)
    obtain ⟨i,rfl,hi⟩ := hb
    apply WP.spec_mono (TurnOpening.bottom hop hp i hi)
    rintro ⟨result,r⟩ ⟨_,hinv,_⟩; exact ⟨InteractionControl.opening hinv,fun _ _ => hinv⟩
  | Main1 | Main2 =>
    exact False.elim (priority (by simp [InteractionInvariant.HasPriority,hp]))
  | Attack =>
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | Attack id =>
      apply WP.spec_mono (CombatAPI.attack g (CombatInvariant.attack_domain hv.toInv hp point ho) id
        (CombatInvariant.combat_bound hv.toInv) ha)
      rintro ⟨result,r⟩ ⟨_,n,p,board,combat,_,_,_,_,_,rfl⟩
      exact ⟨⟨h.control.window,h.control.closed⟩,from_closed (by simp [Closed,hp])⟩
    | FinishAttacks =>
      apply WP.spec_mono (CombatAPI.finish_attacks g (CombatInvariant.attack_domain hv.toInv hp point ho))
      rintro ⟨result,r⟩ ⟨_,rfl⟩
      refine from_result ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [InteractionControl.Window,hp]
    | _ => simp_all [CombatAPI.attackMenu,CombatMenus.attacks]
  | Block =>
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | Block b a =>
      apply WP.spec_mono (CombatAPI.block g (CombatInvariant.block_domain hv.toInv hp point ho) b a ha)
      rintro ⟨result,r⟩ ⟨_,n,c,blockers,assigned,combat,_,_,_,_,_,_,rfl⟩
      exact ⟨⟨h.control.window,h.control.closed⟩,from_closed (by simp [Closed,hp])⟩
    | FinishBlocks =>
      apply WP.spec_mono (CombatAPI.finish_blocks g (CombatInvariant.block_domain hv.toInv hp point ho))
      rintro ⟨result,r⟩ ⟨_,rfl⟩
      refine from_result ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [InteractionControl.Window,hp]
    | _ => simp_all [CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices]
  | Damage =>
    have holder : g.priority.holder = g.active := by rw [h.control.closed point (Or.inr (Or.inr (Or.inl hp)))]
    simp only [hp] at hm
    cases a with
    | Assign attacker blocker =>
      apply WP.spec_mono (AdvancedAssignBlocker.assign hv.toInv hp point holder ho attacker blocker actions hm ha)
      rintro ⟨result,r⟩ ⟨_,_,i,k,c,v,_,_,_,_,_,he⟩
      exact ⟨InteractionControlFrames.advance (g := AdvancedAllocationDomain.allocate g _ _ _ _) hp ⟨h.control.window,h.control.closed⟩ he,
        from_closed (InterfaceClosed.assign he (by simp [Closed,hp]))⟩
    | AssignPlayer attacker =>
      apply WP.spec_mono (AdvancedAssignPlayer.assign hv.toInv hp point holder ho attacker actions hm ha)
      rintro ⟨result,r⟩ ⟨_,_,i,c,v,_,_,_,_,he⟩
      exact ⟨InteractionControlFrames.advance (g := AdvancedAllocationDomain.allocate g _ _ _ _) hp ⟨h.control.window,h.control.closed⟩ he,
        from_closed (InterfaceClosed.assign he (by simp [Closed,hp]))⟩
    | Concede => exact False.elim (hc rfl)
    | _ =>
      rcases hm with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩ <;>
        simp [AdvancedMenus.choices] at ha
  | Cleanup =>
    simp only [hp] at hm
    rw [hm] at ha
    simp only [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha | ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hn := List.mem_range.mp hi
      have hi' : (index i).val < (seat g).hand.length := by
        rw [DeploymentMenus.index_nat i (by omega)]; exact hn
      have hb := (TurnBounds.card_bounds hv).2
      apply WP.spec_mono (TurnAPI.discard g hp point ho
        (fun p => (hb p).2.2.2) (fun p => (hb p).1) (fun p => (hb p).2.1)
        (by simpa [TurnCleanup.seatAt,InteractionCleanup.seatAt,seat_at] using (hb g.actor).2.2.1)
        (TurnState.live_turn_bound hv.draws (by simp [TwoDeck.abstract,ho])) (index i) hi')
      rintro ⟨result,r⟩ ⟨_,hand,graveyard,_,_,he⟩
      exact from_result (InteractionControlBoundaries.cleanup (g := TurnAPI.discarded g hand graveyard) hp ⟨h.control.window,h.control.closed⟩ he)
    · exact False.elim (hc ha)


theorem accepted {decks g} (h : Domain decks g) (ho : g.outcome = none)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (a : Action) (ha : a ∈ actions) :
    Game.apply g g.actor a ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (InterfaceSafety.accepted h ho actions hm a ha)
    (stage h ho actions hm a ha))
  rintro ⟨result,r⟩ ⟨⟨hok,hinv⟩,hstage⟩
  exact ⟨hok,hinv,hstage.1,hstage.2⟩

end InterfacePreserve
