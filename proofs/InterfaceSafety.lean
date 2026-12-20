import InterfaceMenu
import TurnBounds
import InteractionPriorityInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceSafety
open DeploymentAPI OpeningActions

/-- The opening stage carries its already initialized and preserved stronger
    bookkeeping invariant; all stages carry the established public invariant. -/
structure Domain (decks : Fin 2 → cards.Deck) (g : Game) : Prop where
  state : TurnPreserve.Inv (fun p => Opening.deckWhite (decks (OpeningInvariant.finPlayer p))) g
  control : InteractionControl.Compatible g
  opening : (g.phase = .Mulligan ∨ g.phase = .Bottom) → g.outcome = none → OpeningInvariant.Inv decks g

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Domain (OpeningRound.get decks) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact ⟨TurnOpening.from_opening h,InteractionControl.opening h,fun _ _ => h⟩

/-- Every menu entry terminates without a Rust failure and is accepted.
    Integer and indexing safety come from the initialized/preserved stage
    invariants, not a premise that the implementation returned successfully. -/
theorem accepted {decks g} (h : Domain decks g) (ho : g.outcome = none)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (a : Action) (ha : a ∈ actions) :
    Game.apply g g.actor a ⦃ r => r.1 = .Ok () ∧
      TurnPreserve.Inv (fun p => Opening.deckWhite (decks (OpeningInvariant.finPlayer p))) r.2 ⦄ := by
  have hv := h.state
  have hh : (seat g).hand.length ≤ 40 := by
    simpa [TwoDeck.abstract,TwoDeck.seat,seat_at] using
      (hv.valid.1 (TwoDeck.player g.actor)).2.2.1
  by_cases hc : a = .Concede
  · subst a
    exact TurnFrames.concede hv ho
  by_cases priority : InteractionInvariant.HasPriority g
  · obtain ⟨actual,menu,specified⟩ := InterfaceClone.returns (InterfaceMenu.total hv.toInv)
    have same := InterfaceMenu.unique hm specified
    exact InteractionPriorityInvariant.accepted hv h.control.window priority ho actual menu a (same ▸ ha)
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
    exfalso
    exact priority (by simp [InteractionInvariant.HasPriority,hp])
  | Attack =>
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | Attack id => exact TurnCombat.attack hv hp point ho id ha
    | FinishAttacks => exact TurnCombat.finish_attacks hv hp point ho
    | _ => simp_all [CombatAPI.attackMenu,CombatMenus.attacks]
  | Block =>
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | Block b a => exact TurnCombat.block hv hp point ho b a ha
    | FinishBlocks => exact TurnCombat.finish_blocks hv hp point ho
    | _ => simp_all [CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices]
  | Damage =>
    have holder : g.priority.holder = g.active := by rw [h.control.closed point (Or.inr (Or.inr (Or.inl hp))) ]
    simp only [hp] at hm
    cases a with
    | Assign attacker blocker => exact TurnCombat.assign hv hp point holder ho attacker blocker actions hm ha
    | AssignPlayer attacker => exact TurnCombat.assign_player hv hp point holder ho attacker actions hm ha
    | Concede => exact False.elim (hc rfl)
    | _ =>
      rcases hm with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩ <;>
        simp [AdvancedMenus.choices] at ha
  | Cleanup =>
    have holder : g.priority.holder = g.active := by rw [h.control.closed point (Or.inr (Or.inr (Or.inr hp)))]
    simp only [hp] at hm
    rw [hm] at ha
    simp only [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha | ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hn := List.mem_range.mp hi
      apply TurnDiscard.discard hv hp point holder ho (index i)
      rw [DeploymentMenus.index_nat i (by omega)]
      exact hn
    · exact False.elim (hc ha)

end InterfaceSafety
