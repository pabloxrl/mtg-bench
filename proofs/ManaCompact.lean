import ManaHistory

open Aeneas Aeneas.Std mtg_engine
namespace ManaCompact
open ManaGame ManaHistory

/-- Canonical resource evolution has a unique exact endpoint. Unlike Expanded,
it never activates mana that is later lost unused. -/
def Compact (s : ManaTrace.Resources) (es : List ManaTrace.Event) (t : ManaTrace.Resources) : Prop :=
  ManaTrace.Collapsed s.lands s.ready es t.lands t.ready

theorem cast_step {decks g} (h : InterfaceSafety.Domain decks g) (actor : Player) (i : Usize) :
    Game.apply g actor (.Cast i) ⦃ r => r.1 = .Ok () → ∀ p,
      Compact (Projection g p)
        (if p = g.actor then [.spend (ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]!)] else [])
        (Projection r.2 p) ⦄ := by
  apply WP.spec_mono (Composition.step_refines h actor (.Cast i))
  intro r hr hok p
  obtain ⟨ho,ha,actions,hm,hmem⟩ := hr.1.1.mp hok
  have hp := Priority.menu_cast_main hm hmem
  have hd := DeploymentInvariant.domain h.state.toInv hp ho
  have hmenu : actions = DeploymentMenus.menu g := by
    rcases hp with hp | hp <;> simpa [InterfaceMenu.Menu,ho,hp] using hm
  have hc := (DeploymentMenus.cast_mem g i (by simpa [DeploymentAPI.seat_at] using hd.hand_bound)).mp (hmenu ▸ hmem)
  obtain ⟨hi,c,he,hl,hpay⟩ := hc
  have hec : (DeploymentAPI.seat g).hand.val[i.val]! = c := by
    apply List.getElem!_of_getElem?
    simpa [DeploymentAPI.seat_at] using he
  obtain ⟨ids,hids,heffect⟩ := hr.1.2.2 hok
  have counts := cast_deployed heffect (by simpa only [hec] using hl) hids p
  have budget : ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]! ≤ ready (boardAt g g.actor) := by
    unfold boardAt TurnCleanup.seatAt
    rw [ready_scanned,DeploymentAPI.seat_at,hec]
    simpa only [← hd.actor,DeploymentAPI.seat_at,ManaTrace.cost] using hpay.2
  unfold Compact Projection
  rw [counts.1,counts.2]
  by_cases hp : p = g.actor
  · subst p
    simp only [↓reduceIte]
    exact .spend budget (.nil _ _)
  · simp only [hp,↓reduceIte,Nat.sub_zero]
    exact .nil _ _

theorem land_step {decks g} (h : InterfaceSafety.Domain decks g) (actor : Player) (i : Usize) :
    Game.apply g actor (.PlayLand i) ⦃ r => r.1 = .Ok () → ∀ p,
      Compact (Projection g p) (if p = g.actor then [.land] else [])
        (Projection r.2 p) ⦄ := by
  apply WP.spec_mono (Composition.step_refines h actor (.PlayLand i))
  intro r hr hok p
  obtain ⟨ho,ha,actions,hm,hmem⟩ := hr.1.1.mp hok
  have hp := Priority.menu_land_main hm hmem
  have hd := DeploymentInvariant.domain h.state.toInv hp ho
  have hmenu : actions = DeploymentMenus.menu g := by
    rcases hp with hp | hp <;> simpa [InterfaceMenu.Menu,ho,hp] using hm
  obtain ⟨hi,⟨c,he,hl⟩,_⟩ := (DeploymentMenus.play_mem g i
    (by simpa [DeploymentAPI.seat_at] using hd.hand_bound)).mp (hmenu ▸ hmem)
  have hec : (DeploymentAPI.seat g).hand.val[i.val]! = c := by
    apply List.getElem!_of_getElem?
    simpa [DeploymentAPI.seat_at] using he
  have counts := land_deployed (hr.1.2.2 hok) (by simpa only [hec] using hl) p
  unfold Compact Projection
  rw [counts.1,counts.2]
  by_cases hp : p = g.actor
  · simp only [hp,↓reduceIte]
    exact .land (.nil _ _)
  · simp only [hp,↓reduceIte,Nat.add_zero]
    exact .nil _ _

theorem cleanup_trace {g r} (h : TurnCleanup.Effect g r) (p : Player) :
    Compact (Projection g p) (cleanupEvents g r p) (Projection r p) := by
  have hc := cleaned h p
  unfold Compact Projection
  change ManaTrace.Collapsed (lands (boardAt g p)) (ready (boardAt g p)) _ _ _
  change lands (boardAt r p) = _ ∧ ready (boardAt r p) = _ at hc
  rw [hc.1,hc.2]
  unfold cleanupEvents
  split
  · exact .boundary (.nil _ _)
  · exact .boundary (.untap (.nil _ _))

theorem counts_trace {g r} (h : Counts g r) (p : Player) :
    Compact (Projection g p) [] (Projection r p) := by
  have hc := h p
  have he : Projection r p = Projection g p := by
    unfold Projection boardAt
    rw [hc.1,hc.2]
  rw [he]
  exact .nil _ _

theorem counts_boundary {g r} (h : Counts g r) (p : Player) :
    Compact (Projection g p) [.boundary] (Projection r p) :=
  .boundary (counts_trace h p)

/-- Every actual action, including atomic rejection, admits its labeled resource
trace. All loop and state preconditions come from the preserved domain. -/
theorem transition {decks g} (h : InterfaceSafety.Domain decks g) (actor : Player) (a : Action) :
    Game.apply g actor a ⦃ r =>
      (r.1 = .Ok () → ∀ p, Compact (Projection g p) (events g a r.2 p) (Projection r.2 p)) ∧
      (∀ error, r.1 = .Err error → ∀ p, Compact (Projection g p) [] (Projection r.2 p)) ⦄ := by
  obtain ⟨r,hr,hstep⟩ := InterfaceClone.returns (Composition.step_refines h actor a)
  rw [hr]
  simp only [WP.spec_ok]
  constructor
  · intro hok p
    have he := hstep.1.2.2 hok
    obtain ⟨ho,ha,actions,hm,hmem⟩ := hstep.1.1.mp hok
    cases a with
    | Cast i =>
      have hc := cast_step h actor i
      rw [hr] at hc
      simp only [WP.spec_ok] at hc
      exact hc hok p
    | PlayLand i =>
      have hc := land_step h actor i
      rw [hr] at hc
      simp only [WP.spec_ok] at hc
      exact hc hok p
    | Keep => exact counts_trace (declared_counts he.1) p
    | Mulligan => exact counts_trace (declared_counts he.1) p
    | Bottom i => exact counts_trace (bottom_counts he) p
    | Concede =>
      rw [he]
      exact .nil _ _
    | Attack id =>
      have hp := menu_attack_phase hm hmem
      have hm' : actions = CombatAPI.attackMenu g := by simpa [InterfaceMenu.Menu,ho,hp] using hm
      exact counts_trace (attacked h.state.toInv (hm' ▸ hmem) he) p
    | Block blocker attacker =>
      obtain ⟨n,c,blockers,assigned,combat,hn,hc,hca,hb,has,hcomb,he⟩ := he
      rw [he]
      exact .nil _ _
    | FinishAttacks =>
      simp only [Composition.Effect] at he
      split at he <;> rw [he] <;> exact .boundary (.nil _ _)
    | FinishBlocks =>
      obtain ⟨initial,_,hf,had⟩ := he
      have hc := advanced had
      rw [hf] at hc
      exact counts_boundary hc p
    | Assign attacker blocker =>
      obtain ⟨i,k,c,v,hc,hatt,hb,hk,hv,had⟩ := he
      have hc := advanced had p
      have hf : Counts g r.2 := by intro q; exact advanced had q
      simp only [events]
      split <;> first | exact counts_boundary hf p | exact counts_trace hf p
    | AssignPlayer attacker =>
      obtain ⟨i,c,v,hc,hatt,hpermit,hv,had⟩ := he
      have hc := advanced had p
      have hf : Counts g r.2 := by intro q; exact advanced had q
      simp only [events]
      split <;> first | exact counts_boundary hf p | exact counts_trace hf p
    | Pass =>
      simp only [Composition.Effect] at he
      simp only [events]
      split at he
      · rename_i hp
        rw [if_pos hp,he]
        exact .boundary (.nil _ _)
      · rename_i hp
        rw [if_neg hp]
        exact cleanup_trace he p
    | Discard i =>
      obtain ⟨hand,grave,hh,hgrave,hcleanup⟩ := he
      have hc := cleanup_trace hcleanup p
      have counts := cleaned hcleanup p
      change lands (boardAt r.2 p) = _ ∧ ready (boardAt r.2 p) = _ at counts
      change lands (boardAt r.2 p) = lands (boardAt (TurnAPI.discarded g hand grave) p) ∧
        ready (boardAt r.2 p) = (if r.2.turn = g.turn ∨ p ≠ Foundation.other g.active then
          ready (boardAt (TurnAPI.discarded g hand grave) p) else lands (boardAt (TurnAPI.discarded g hand grave) p)) at counts
      rw [discarded_board] at counts
      simp only [events]
      split
      · rename_i ht
        have he : Projection r.2 p = Projection g p := by
          unfold Projection
          rw [counts.1,counts.2]
          simp only [ht,true_or,↓reduceIte]
        rw [he]; exact .nil _ _
      · have hproj : Projection (TurnAPI.discarded g hand grave) p = Projection g p := by
          unfold Projection
          rw [discarded_board]
        rw [hproj] at hc
        exact hc
  · intro error he p
    rw [hstep.1.2.1 error he]
    exact .nil _ _



theorem unique {l r es l1 r1 l2 r2}
    (a : ManaTrace.Collapsed l r es l1 r1) (b : ManaTrace.Collapsed l r es l2 r2) :
    l1 = l2 ∧ r1 = r2 := by
  induction a generalizing l2 r2 with
  | nil => cases b; exact ⟨rfl,rfl⟩
  | spend hn ha ih => cases b with | spend hn hb => exact ih hb
  | boundary ha ih => cases b with | boundary hb => exact ih hb
  | land ha ih => cases b with | land hb => exact ih hb
  | untap ha ih => cases b with | untap hb => exact ih hb

theorem append {l r es lm rm fs lt rt}
    (h : ManaTrace.Collapsed l r es lm rm) (k : ManaTrace.Collapsed lm rm fs lt rt) :
    ManaTrace.Collapsed l r (es ++ fs) lt rt := by
  induction h with
  | nil => exact k
  | spend hn h ih => exact .spend hn (ih k)
  | boundary h ih => exact .boundary (ih k)
  | land h ih => exact .land (ih k)
  | untap h ih => exact .untap (ih k)

/-- Canonical endpoints dominate every explicit activation/spending realization
of the same events, including floating mana carried between casts and wasted at
arbitrary phase boundaries. -/
theorem dominates {s canonical es t last}
    (hl : s.lands = canonical.lands) (hb : s.ready + s.floating ≤ canonical.ready)
    (expanded : ManaTrace.Expanded s es t) (compact : Compact canonical es last) :
    t.lands = last.lands ∧ t.ready + t.floating ≤ last.ready := by
  obtain ⟨rt,hr,hbudget⟩ := ManaTrace.erase expanded canonical.ready hb
  rw [hl] at hr
  have he := unique hr compact
  exact ⟨he.1,he.2 ▸ hbudget⟩

theorem history {decks g} (h : InterfaceSafety.Domain decks g) (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ last => InterfaceSafety.Domain decks last ∧
      ∃ es, Labeled g xs es last ∧ ∀ p,
        Compact (Projection g p) (es p) (Projection last p) ⦄ := by
  induction xs generalizing g with
  | nil =>
    simp only [InterfaceReplay.replay,WP.spec_ok]
    exact ⟨h,_,.nil g,fun p => .nil _ _⟩
  | cons x xs ih =>
    obtain ⟨r,hr,hs⟩ := InterfaceClone.returns (Composition.step_refines h x.1 x.2)
    have ht := transition h x.1 x.2
    rw [hr] at ht
    simp only [WP.spec_ok] at ht
    have first : ∀ p, Compact (Projection g p) (label g x.2 r.1 r.2 p) (Projection r.2 p) := by
      cases he : r.1 with
      | Ok u => cases u; exact ht.1 he
      | Err e => exact ht.2 e he
    simp only [InterfaceReplay.replay,hr,bind_ok]
    apply WP.spec_mono (ih hs.2)
    rintro last ⟨hl,es,hh,hm⟩
    exact ⟨hl,_,.cons hs.1 hh,fun p => append (first p) (hm p)⟩


/-- Both directions of the resource language are connected to the complete
actual initialized game history and its authorized observation. Arbitrary
expanded timing can reduce final availability, but cannot create extra budget. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) (viewer : Player) :
    (do let initial ← Game.new seed decks
        let last ← InterfaceReplay.replay initial xs
        let o ← Game.observe last viewer
        .ok (last,o)) ⦃ r =>
      ∃ initial es, Composition.Initial seed decks initial ∧ Labeled initial xs es r.1 ∧
        Composition.ObservationSpec r.1 viewer r.2 ∧
        ∀ p, Compact ⟨0,0,0⟩ (es p) (ManaHistory.observed r.2 p) ∧
          ManaTrace.Expanded ⟨0,0,0⟩ (es p) (ManaHistory.observed r.2 p) ∧
          ∀ physical, ManaTrace.Expanded ⟨0,0,0⟩ (es p) physical →
            physical.lands = (ManaHistory.observed r.2 p).lands ∧
            physical.ready + physical.floating ≤ (ManaHistory.observed r.2 p).ready ⦄ := by
  step with Composition.initial_refines seed decks as ⟨initial,hi,hinit⟩
  step with history hinit xs as ⟨last,hl,es,hh,hm⟩
  step with Composition.observation_refines hl viewer as ⟨o,ho⟩
  obtain ⟨actions,hmenu,he⟩ := ho
  refine ⟨initial,es,hi,hh,⟨actions,hmenu,he⟩,?_⟩
  intro p
  have hb := (hi.2.2 (TwoDeck.player p)).2.2.2.2.1
  have hz : Projection initial p = ⟨0,0,0⟩ := by
    change (TurnCleanup.seatAt initial p).board.val = [] at hb
    simp only [Projection,boardAt,hb,lands,ready,List.filter_nil,List.length_nil]
  rw [he,ManaHistory.observed_view]
  have hc := hm p
  rw [hz] at hc
  refine ⟨hc,ManaTrace.expand hc,?_⟩
  intro physical hp
  exact dominates rfl (by simp) hp hc

end ManaCompact
