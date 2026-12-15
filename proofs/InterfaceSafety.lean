import InterfaceMenu
import TurnBounds

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceSafety
open DeploymentAPI OpeningActions

/-- The opening stage carries its already initialized and preserved stronger
    bookkeeping invariant; all stages carry the established public invariant. -/
structure Domain (decks : Fin 2 → cards.Deck) (g : Game) : Prop where
  state : TurnPreserve.Inv (fun p => Opening.deckWhite (decks (OpeningInvariant.finPlayer p))) g
  opening : (g.phase = .Mulligan ∨ g.phase = .Bottom) → g.outcome = none → OpeningInvariant.Inv decks g

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Domain (OpeningRound.get decks) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact ⟨TurnOpening.from_opening h,fun _ _ => h⟩

/-- Every menu entry terminates without a Rust failure and is accepted.
    Integer and indexing safety come from the initialized/preserved stage
    invariants, not a premise that the implementation returned successfully. -/
theorem accepted {decks g} (h : Domain decks g) (ho : g.outcome = none)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (a : Action) (ha : a ∈ actions) :
    Game.apply g g.actor a ⦃ r => r.1 = .Ok () ∧
      TurnPreserve.Inv (fun p => Opening.deckWhite (decks (OpeningInvariant.finPlayer p))) r.2 ⦄ := by
  have hv := h.state
  have hh : (seat g).hand.length ≤ 40 := by
    simpa [seat_at,TurnCleanup.seatAt] using (TurnBounds.card_bounds hv).2 g.actor |>.1
  by_cases hc : a = .Concede
  · subst a
    exact TurnFrames.concede hv ho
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
      rintro ⟨result,r⟩ ⟨hok,_,hinv⟩; exact ⟨hok,hinv⟩
    · have hl : (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7 := by
        have hx : (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7 := by
          split at ha <;> simp_all
        cases hact : g.actor <;> simpa [TwoDeck.atPlayer,TwoDeck.player,OpeningRound.get,
          OpeningTransition.actorFin,OpeningTransition.actorIndex,hact] using hx
      apply WP.spec_mono (TurnOpening.declaration hop hp true (by intros; exact hl))
      rintro ⟨result,r⟩ ⟨hok,_,hinv⟩; exact ⟨hok,hinv⟩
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
    rintro ⟨result,r⟩ ⟨hok,_,hinv⟩; exact ⟨hok,hinv⟩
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
      exact TurnFrames.play_land hv hphase ho i (by simpa [seat_at] using hi) (by simpa [hec] using hl) hland
    | Cast i =>
      have hx := (DeploymentMenus.cast_mem g i (by simpa [seat_at] using hh)).mp ha
      obtain ⟨hi,c,he,hl,hpay⟩ := hx
      have hec : (seat g).hand.val[i.val]! = c := by
        rw [← seat_at,List.getElem!_eq_getElem?_getD,he]; rfl
      have hactor := (DeploymentInvariant.domain hv.toInv hphase ho).actor
      apply TurnFrames.cast hv hphase ho i (by simpa [seat_at] using hi) (by simpa [hec] using hl)
      simpa only [hec,← hactor,seat_at] using hpay
    | Pass =>
      first | exact TurnPass.pass_main1 hv hp ho
            | apply WP.spec_mono (TurnPass.pass_main2 hv hp ho)
              rintro ⟨result,r⟩ ⟨hok,hinv,_⟩; exact ⟨hok,hinv⟩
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
    | Attack id => exact TurnCombat.attack hv hp ho id ha
    | FinishAttacks => exact TurnCombat.finish_attacks hv hp ho
    | _ => simp_all [CombatAPI.attackMenu,CombatMenus.attacks]
  | Block =>
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | Block b a => exact TurnCombat.block hv hp ho b a ha
    | FinishBlocks => exact TurnCombat.finish_blocks hv hp ho
    | _ => simp_all [CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices]
  | Damage =>
    simp only [hp] at hm
    cases a with
    | Assign attacker blocker => exact TurnCombat.assign hv hp ho attacker blocker actions hm ha
    | AssignPlayer attacker => exact TurnCombat.assign_player hv hp ho attacker actions hm ha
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
      apply TurnDiscard.discard hv hp ho (index i)
      rw [DeploymentMenus.index_nat i (by omega)]
      exact hn
    · exact False.elim (hc ha)

end InterfaceSafety
