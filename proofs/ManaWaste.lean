import ManaOrderTrace

open Aeneas Aeneas.Std mtg_engine
namespace ManaWaste
open ManaOrder

/-- For an accepted reachable cast, any eligible activation batch at least as
large as the cost has a concrete bounded deployment state. Treating the excess
as expired mana cannot add any successful future gameplay continuation. This
statement intentionally does not equate wasted and canonical menus. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g past) ⦃ g =>
      ∀ actor i, Game.apply g actor (.Cast i) ⦃ r => r.1 = .Ok () →
        ∀ extra : List Nat, extra.Nodup →
          ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]! ≤ extra.length →
          (∀ j ∈ extra, j < (DeploymentAPI.seat g).board.val.length ∧
            Mana.availableAt (DeploymentAPI.seat g).board.val j = true) →
          ∃ alternative, DeploymentAPI.Effect g i false extra alternative ∧
            State alternative r.2 ∧
            ∀ xs last, DecisionTrace.Execution alternative xs last →
              ∃ last', DecisionTrace.Execution r.2 xs last' ∧ State last last' ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks past)
  rintro g ⟨initial,hi,history,hg⟩ actor i
  apply WP.spec_mono (Composition.step_refines hg actor (.Cast i))
  rintro r ⟨hs,hd⟩ hok extra hn hcost hel
  obtain ⟨ho,hactor,actions,hm,ha⟩ := hs.1.mp hok
  have hp := Priority.menu_cast_main hm ha
  have d := DeploymentInvariant.domain hg.state.toInv hp ho
  have hmenu : actions = DeploymentMenus.menu g := by
    rcases hp with hp | hp <;> simpa [InterfaceMenu.Menu,ho,hp] using hm
  have hc : Action.Cast i ∈ DeploymentMenus.menu g := hmenu ▸ ha
  have hindex := (DeploymentMenus.cast_mem g i (by simpa using d.hand_bound)).mp hc
  have hbound : i.val < (DeploymentAPI.seat g).hand.length := by simpa using hindex.1
  obtain ⟨selected,hpay,he⟩ := hs.2.2 hok
  obtain ⟨alternative,halt⟩ := ManaDeployment.exists_effect hg hp ho i hbound false extra
  have had := ManaDeployment.domain hg hp ho hbound halt
  have hselected := Mana.payment_sound _ _ _ hpay
  have hlen : selected.length ≤ extra.length := by
    rw [hselected.2.1]
    exact hcost
  have hb : Covers (Deployment.tapped (DeploymentAPI.seat g).board.val extra)
      (Deployment.tapped (DeploymentAPI.seat g).board.val selected) :=
    spent ⟨rfl,Nat.le_refl _⟩ hn hselected.1 hlen hel hselected.2.2.1
  have heq := ManaOrderTransport.deployment (ManaOrderTransport.refl g) halt he hb
  refine ⟨alternative,halt,heq,?_⟩
  intro xs last run
  obtain ⟨last',hex,hs,_,_⟩ := ManaOrderTrace.successful heq had hd run
  exact ⟨last',hex,hs⟩

end ManaWaste
