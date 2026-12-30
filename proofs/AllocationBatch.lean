import Composition
import AdvancedAllocationAudit

open Aeneas Aeneas.Std mtg_engine
namespace AllocationBatch
open AdvancedAllocationTargets AdvancedAllocationAudit AdvancedAllocationLegality AdvancedAllocationContext

/-- Allocation choices are offered only in a closed damage decision. -/
theorem menu_action_closed {decks g actions i j} (h : ActivatedGlobal.Inv decks g)
    (hm : InterfaceMenu.Menu g actions) (ha : action i j ∈ actions) :
    g.priority_point = none ∧ g.phase = .Damage := by
  cases j with
  | none => exact InteractionDecisionPhase.closed h (a := .AssignPlayer i) trivial hm ha
  | some b => exact InteractionDecisionPhase.closed h (a := .Assign i b) trivial hm ha

def Stopped (g : Game) : Prop := g.phase = .Main2 ∨ g.priority_point.isSome = true

inductive Prefix : Game → List (U8 × Option U8) → Game → Prop where
  | nil (g) : Prefix g [] g
  | cons {g a b middle choices last} : Game.apply g g.actor (action a b) = .ok (.Ok (),middle) →
      Prefix middle choices last → Prefix g ((a,b)::choices) last

theorem stopped {decks g xs last} (hg : InterfaceSafety.Domain decks g)
    (hp : Stopped g) (h : Prefix g xs last) : xs = [] ∧ last = g := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons g a b middle choices last hr tail =>
    have hs := Composition.step_refines hg g.actor (action a b)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    obtain ⟨_,_,actions,hm,ha⟩ := hs.1.1.mp rfl
    obtain ⟨point,phase⟩ := menu_action_closed hg hm ha
    rcases hp with hp | hp <;> simp_all

/-- Each actual damage allocation batch ends at its next response window,
    or at a terminal result. Later damage requires real priority passes. -/
inductive Resolved : Game → Game → Prop where
  | complete (target : AdvancedAllocationTargets.Target) {before after : Game} : Fits before target →
      AdvancedAllocationTargets.Resolved before target after → Stopped after → Resolved before after

theorem prepend {before mid after} (hs : snapshot mid = snapshot before)
    (hb : ∀ t, Fits mid t → Fits before t) (h : Resolved mid after) : Resolved before after := by
  have move {t r} (h : AdvancedAllocationTargets.Resolved mid t r) :
      AdvancedAllocationTargets.Resolved before t r := by
    obtain ⟨full,hfull,ht,hn,he⟩ := h
    exact ⟨full,hfull.trans hs,ht,hn,he⟩
  cases h with
  | complete t ht hr hp => exact .complete t (hb t ht) (move hr) hp

theorem completed {before mid after}
    (hc : MatrixDomain mid) (hs : snapshot mid = snapshot before)
    (hb : ∀ t, Fits mid t → Fits before t) (hlegal : PlayerSafe mid)
    (hn : AdvancedPending.Next mid none) (he : AdvancedAdvance.Transition mid after)
    (hp : Stopped after) : Resolved before after := by
  obtain ⟨t,ht⟩ := hc.target
  have hf := AdvancedAllocationMatrix.target_legal hc.toDomain ht hn hlegal
  exact .complete t (hb t hf) ⟨mid,hs,ht,hn,he⟩ hp

theorem sound {decks g xs last} (hg : InterfaceSafety.Domain decks g)
    (hlegal : PlayerSafe g) (hp : g.phase = .Damage) (point : g.priority_point = none)
    (h : Prefix g xs last) (hlast : Stopped last) : Resolved g last := by
  induction h with
  | nil g => rcases hlast with hlast | hlast <;> simp_all
  | @cons g a b middle choices last hr tail ih =>
    have hs := Composition.step_refines hg g.actor (action a b)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    obtain ⟨ho,_,actions,hm,ha⟩ := hs.1.1.mp rfl
    have hm' : CombatAssignMenu.Menu g actions := by
      simpa [InterfaceMenu.Menu,hp,ho,point] using hm
    have effect := hs.1.2.2 rfl
    obtain ⟨mid,hcontext,hsnap,hback,hsafe,hpoint,hphase,hout,he⟩ :=
      AdvancedAllocationAudit.effect (hg ho) hp point ho hlegal hm' ha effect
    have midpoint : mid.priority_point = none := hpoint.trans point
    have he' := he
    have complete (hn : AdvancedPending.Next mid none) (stop : Stopped middle) : Resolved g last := by
      obtain ⟨_,rfl⟩ := stopped hs.2 stop tail
      exact completed hcontext hsnap hback hsafe hn he' stop
    cases he with
    | pending i hn => exact prepend hsnap hback (ih hs.2 hsafe (hphase.trans hp) midpoint hlast)
    | terminal first hn effect over => exact complete hn (Or.inl rfl)
    | normal first pruned hn effect live normal frame retained => exact complete hn (Or.inr rfl)
    | early first pruned hn effect live firstStep frame retained => exact complete hn (Or.inr rfl)

/-- Reconstructed targets satisfy combined power and trample lethality. -/
theorem target_legal {g t} (hd : CombatPending.Domain g) (ht : Full g t)
    (hn : AdvancedPending.Next g none) (hs : PlayerSafe g) : Fits g t :=
  AdvancedAllocationMatrix.target_legal hd ht hn hs

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Damage → g.priority_point = none → ∀ xs last, Prefix g xs last → Stopped last →
        Resolved g last ⦄ := by
  apply WP.spec_mono (AdvancedAllocationLegality.initialized seed decks legacy past)
  rintro g ⟨hg,hs⟩ hp point xs last h hl
  exact sound hg hs hp point h hl

end AllocationBatch
