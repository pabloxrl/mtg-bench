import InterfaceSafety
import InterfaceClosed

open Aeneas Aeneas.Std mtg_engine
namespace InterfacePreserve
open InterfaceSafety InterfaceClosed DeploymentAPI OpeningActions

def OpeningCondition (decks : Fin 2 → cards.Deck) (g : Game) : Prop :=
  (g.phase = .Mulligan ∨ g.phase = .Bottom) → g.outcome = none → OpeningInvariant.Inv decks g

theorem from_closed {decks g} (h : Closed g) : OpeningCondition decks g := by
  rintro (hp | hp) _
  · exact False.elim (h.1 hp)
  · exact False.elim (h.2 hp)

theorem stage {decks g} (h : Domain decks g) (ho : g.outcome = none)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (a : Action) (ha : a ∈ actions) :
    Game.apply g g.actor a ⦃ r => OpeningCondition decks r.2 ⦄ := by
  have hv := h.state
  have hh : (seat g).hand.length ≤ 40 := by
    simpa [seat_at,TurnCleanup.seatAt] using (TurnBounds.card_bounds hv).2 g.actor |>.1
  by_cases hc : a = .Concede
  · subst a
    apply WP.spec_mono (TurnOutcomes.concede hv.toInv ho)
    rintro ⟨result,r⟩ ⟨_,rfl⟩
    simp [OpeningCondition]
  unfold InterfaceMenu.Menu at hm
  simp only [ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hm
  cases hp : g.phase with
  | Mulligan =>
    have hop := h.opening (Or.inl hp) ho
    simp only [hp] at hm
    rw [hm] at ha
    have hk : a = .Keep ∨ a = .Mulligan := by
      split at ha <;> simp_all
    rcases hk with rfl | rfl
    · apply WP.spec_mono (TurnOpening.declaration hop hp false (by simp))
      rintro ⟨result,r⟩ ⟨_,hinv,_⟩; exact fun _ _ => hinv
    · have hl : (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7 := by
        have hx : (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7 := by
          split at ha <;> simp_all
        cases hact : g.actor <;> simpa [TwoDeck.atPlayer,TwoDeck.player,OpeningRound.get,
          OpeningTransition.actorFin,OpeningTransition.actorIndex,hact] using hx
      apply WP.spec_mono (TurnOpening.declaration hop hp true (by intros; exact hl))
      rintro ⟨result,r⟩ ⟨_,hinv,_⟩; exact fun _ _ => hinv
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
    rintro ⟨result,r⟩ ⟨_,hinv,_⟩; exact fun _ _ => hinv
  | Main1 | Main2 =>
    have hphase : g.phase = .Main1 ∨ g.phase = .Main2 := by simp_all
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | PlayLand i =>
      have hx := (DeploymentMenus.play_mem g i (by simpa [seat_at] using hh)).mp ha
      obtain ⟨hi,⟨c,he,hl⟩,hland⟩ := hx
      have hec : (seat g).hand.val[i.val]! = c := by
        rw [← seat_at,List.getElem!_eq_getElem?_getD,he]; rfl
      apply WP.spec_mono (DeploymentInvariant.play_valid hv.toInv hphase ho i
        (by simpa [seat_at] using hi) (by simpa [hec] using hl) hland)
      rintro ⟨result,r⟩ ⟨_,_,he⟩
      exact from_closed (InterfaceClosed.deployment he (by rcases hphase with h | h <;> simp [Closed,h]))
    | Cast i =>
      have hx := (DeploymentMenus.cast_mem g i (by simpa [seat_at] using hh)).mp ha
      obtain ⟨hi,c,he,hl,hpay⟩ := hx
      have hec : (seat g).hand.val[i.val]! = c := by
        rw [← seat_at,List.getElem!_eq_getElem?_getD,he]; rfl
      have hactor := (DeploymentInvariant.domain hv.toInv hphase ho).actor
      have hpay' : Mana.Payable (seat g).board.val (seat g).hand.val[i.val]! := by
        simpa only [hec,← hactor,seat_at] using hpay
      apply WP.spec_mono (DeploymentInvariant.cast_valid hv.toInv hphase ho i
        (by simpa [seat_at] using hi) (by simpa [hec] using hl) hpay')
      rintro ⟨result,r⟩ ⟨_,_,ids,_,he⟩
      exact from_closed (InterfaceClosed.deployment he (by rcases hphase with h | h <;> simp [Closed,h]))
    | Pass =>
      first
      | apply WP.spec_mono (CombatInvariant.enter_attack g (DeploymentInvariant.domain hv.toInv (Or.inl hp) ho) hp)
        rintro ⟨result,r⟩ ⟨_,rfl⟩
        exact from_closed (by simp [Closed])
      | apply WP.spec_mono (TurnPass.pass_main2 hv hp ho)
        rintro ⟨result,r⟩ ⟨_,_,he⟩
        exact from_closed (InterfaceClosed.cleanup he (by simp [Closed]))
    | Concede => exact False.elim (hc rfl)
    | _ =>
      simp only [DeploymentMenus.menu,List.mem_append,List.mem_cons,List.mem_singleton,
        reduceCtorEq,List.not_mem_nil,or_false,false_or,DeploymentMenus.menuPrefix,List.mem_flatMap] at ha
      obtain ⟨i,_,hi⟩ := ha
      unfold DeploymentMenus.choices at hi
      split at hi <;> (try split_ifs at hi) <;> simp_all
  | Attack =>
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | Attack id =>
      apply WP.spec_mono (CombatAPI.attack g (CombatInvariant.attack_domain hv.toInv hp ho) id
        (CombatInvariant.combat_bound hv.toInv) ha)
      rintro ⟨result,r⟩ ⟨_,n,p,board,combat,_,_,_,_,_,rfl⟩
      exact from_closed (by simp [Closed,hp])
    | FinishAttacks =>
      apply WP.spec_mono (CombatAPI.finish_attacks g (CombatInvariant.attack_domain hv.toInv hp ho))
      rintro ⟨result,r⟩ ⟨_,he⟩
      rw [he]
      split <;> exact from_closed (by simp [Closed])
    | _ => simp_all [CombatAPI.attackMenu,CombatMenus.attacks]
  | Block =>
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | Block b a =>
      apply WP.spec_mono (CombatAPI.block g (CombatInvariant.block_domain hv.toInv hp ho) b a ha)
      rintro ⟨result,r⟩ ⟨_,n,c,blockers,assigned,combat,_,_,_,_,_,_,rfl⟩
      exact from_closed (by simp [Closed,hp])
    | FinishBlocks =>
      apply WP.spec_mono (AdvancedFinish.finish_blocks hv.toInv hp ho)
      rintro ⟨result,r⟩ ⟨_,initial,_,hf,he,_⟩
      exact from_closed (InterfaceClosed.advance he (by rw [hf]; simp [Closed]))
    | _ => simp_all [CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices]
  | Damage =>
    simp only [hp] at hm
    cases a with
    | Assign attacker blocker =>
      apply WP.spec_mono (AdvancedAssignBlocker.assign hv.toInv hp ho attacker blocker actions hm ha)
      rintro ⟨result,r⟩ ⟨_,_,i,k,c,v,_,_,_,_,_,he⟩
      exact from_closed (InterfaceClosed.assign he (by simp [Closed,hp]))
    | AssignPlayer attacker =>
      apply WP.spec_mono (AdvancedAssignPlayer.assign hv.toInv hp ho attacker actions hm ha)
      rintro ⟨result,r⟩ ⟨_,_,i,c,v,_,_,_,_,he⟩
      exact from_closed (InterfaceClosed.assign he (by simp [Closed,hp]))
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
      apply WP.spec_mono (TurnAPI.discard g hp ho
        (fun p => (hb p).2.2.2) (fun p => (hb p).1) (fun p => (hb p).2.1)
        (by simpa [TurnCleanup.seatAt,seat_at] using (hb g.actor).2.2.1)
        (by have := (TurnBounds.turn_bound hv).2 ho; omega) (index i) hi')
      rintro ⟨result,r⟩ ⟨_,hand,graveyard,_,_,he⟩
      exact from_closed (InterfaceClosed.cleanup he (by simp [Closed,TurnAPI.discarded,hp]))
    · exact False.elim (hc ha)


theorem accepted {decks g} (h : Domain decks g) (ho : g.outcome = none)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (a : Action) (ha : a ∈ actions) :
    Game.apply g g.actor a ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (InterfaceSafety.accepted h ho actions hm a ha)
    (stage h ho actions hm a ha))
  rintro ⟨result,r⟩ ⟨⟨hok,hinv⟩,hstage⟩
  exact ⟨hok,hinv,hstage⟩

end InterfacePreserve
