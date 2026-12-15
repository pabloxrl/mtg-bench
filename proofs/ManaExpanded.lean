import ManaCompact
import ManaWaste

open Aeneas Aeneas.Std mtg_engine
namespace ManaExpanded
open ManaGame

/-- The structural game retains the canonical resource budget; the explicit
resource projection retains physical untapped lands and floating mana. This is
an instrumentation of the extracted API, not a second game implementation.
Priority restrictions on activation are composed separately. -/
abbrev Pools := Player → ManaTrace.Resources

def Budget (g : Game) (pools : Pools) : Prop := ∀ p,
  (pools p).lands = (Projection g p).lands ∧
  (pools p).ready + (pools p).floating ≤ (Projection g p).ready

/-- Every non-mana legality condition comes from the independent API menu.
Creature affordability uses the explicit pool plus remaining untapped lands. -/
def Legal (g : Game) (pools : Pools) (actor : Player) (a : Action) : Prop :=
  match a with
  | .Cast i => g.outcome = none ∧ actor = g.actor ∧
      (g.phase = .Main1 ∨ g.phase = .Main2) ∧
      ∃ c, (DeploymentAPI.seat g).hand.val[i.val]? = some c ∧
        ¬(c.val = 0 ∨ c.val = 7 ∨ c.val = 19) ∧ ManaTrace.cost c ≤
          (pools g.active).ready + (pools g.active).floating
  | _ => InterfaceAPI.Legal g actor a

/-- The canonical API guard is redundant whenever an explicit choice is legal.
The invariant used here is subsequently established for every instrumented
history from initialization, not assumed anew at each move. -/
theorem legal {decks g pools p a} (hg : InterfaceSafety.Domain decks g)
    (hb : Budget g pools) (hl : Legal g pools p a) : InterfaceAPI.Legal g p a := by
  cases a <;> try exact hl
  case Cast i =>
    obtain ⟨ho,hp,hphase,c,hc,hn,hcost⟩ := hl
    have d := DeploymentInvariant.domain hg.state.toInv hphase ho
    have hcolor := ManaView.hand_color hg.state.toInv hphase ho c (List.mem_of_getElem? hc)
    have hpay : Mana.Payable (boardAt g g.active) c := by
      apply (ManaObservation.payable_budget _ c hcolor).mpr
      exact Nat.le_trans hcost (hb g.active).2
    refine ⟨ho,hp,DeploymentMenus.menu g,?_,?_⟩
    · rcases hphase with h | h <;> simp [InterfaceMenu.Menu,ho,h]
    · apply (DeploymentMenus.cast_mem g i (by simpa using d.hand_bound)).mpr
      refine ⟨?_,c,?_,hn,?_⟩
      · simpa using (List.getElem?_eq_some_iff.mp hc).1
      · simpa using hc
      · simpa only [boardAt,TurnCleanup.seatAt] using hpay

def activate (pools : Pools) (p : Player) : Pools := fun q =>
  if q = p then {pools q with ready := (pools q).ready - 1, floating := (pools q).floating + 1}
  else pools q

theorem activation_budget {g pools p} (h : Budget g pools) (hp : 0 < (pools p).ready) :
    Budget g (activate pools p) := by
  intro q
  by_cases he : q = p
  · subst q
    have hb := h p
    simp only [activate,↓reduceIte]
    exact ⟨hb.1,by omega⟩
  · simpa only [activate,he,↓reduceIte] using h q

inductive Move where
  | activate (p : Player)
  | act (p : Player) (a : Action)

/-- Resource steps allow arbitrary activation timing. Actual rules effects are
still the extracted transition whose independent specification is Composition.
Explicit resource events are tied to the accepted action, never guessed from
endpoints. A priority trace may restrict this resource overapproximation. -/
inductive Step : Game → Pools → Move → Game → Pools → Prop where
  | tap {g pools p} : 0 < (pools p).ready →
      Step g pools (.activate p) g (activate pools p)
  | act {g pools p a after next} : Legal g pools p a →
      Game.apply g p a = .ok (.Ok (),after) →
      (∀ q, ManaTrace.Expanded (pools q) (ManaHistory.events g a after q) (next q)) →
      Step g pools (.act p a) after next

theorem preserves {decks g pools move after next} (hg : InterfaceSafety.Domain decks g)
    (hb : Budget g pools) (h : Step g pools move after next) :
    InterfaceSafety.Domain decks after ∧ Budget after next := by
  cases h with
  | tap hp => exact ⟨hg,activation_budget hb hp⟩
  | act hl hr hm =>
    rename_i p a
    have hd := Composition.step_refines hg p a
    rw [hr] at hd
    simp only [WP.spec_ok] at hd
    have hc := ManaCompact.transition hg p a
    rw [hr] at hc
    simp only [WP.spec_ok] at hc
    refine ⟨hd.2,?_⟩
    intro q
    exact ManaCompact.dominates (hb q).1 (hb q).2 (hm q) (hc.1 True.intro q)

inductive Trace : Game → Pools → List Move → Game → Pools → Prop where
  | nil (g pools) : Trace g pools [] g pools
  | cons {g pools move middle next moves last final} : Step g pools move middle next →
      Trace middle next moves last final → Trace g pools (move::moves) last final

def erase : List Move → List (Player × Action)
  | [] => []
  | .activate _ :: moves => erase moves
  | .act p a :: moves => (p,a)::erase moves

theorem history {decks g pools moves last final} (hg : InterfaceSafety.Domain decks g)
    (hb : Budget g pools) (h : Trace g pools moves last final) :
    InterfaceSafety.Domain decks last ∧ Budget last final ∧
      InterfaceReplay.replay g (erase moves) = .ok last := by
  induction h with
  | nil => exact ⟨hg,hb,rfl⟩
  | cons step tail ih =>
    have hp := preserves hg hb step
    obtain ⟨hd,hb,hr⟩ := ih hp.1 hp.2
    refine ⟨hd,hb,?_⟩
    cases step with
    | tap => exact hr
    | act hl ha hm =>
      simp only [erase,InterfaceReplay.replay,ha,bind_ok]
      exact hr

/-- Every resource-instrumented history starts with zero lands and zero mana;
all later domain and budget preconditions follow inductively. Erasure preserves
the entire actual structural state, including outcomes and hidden zones. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ initial =>
      ∀ moves last pools, Trace initial (fun _ => ⟨0,0,0⟩) moves last pools →
        Budget last pools ∧ InterfaceReplay.replay initial (erase moves) = .ok last ∧
        Composition.History initial (erase moves) last ∧
        (∀ p a, Legal last pools p a → Game.apply last p a ⦃ r => r.1 = .Ok () ⦄) ∧
        (∀ viewer, Game.observe last viewer ⦃ o => Composition.ObservationSpec last viewer o ⦄) ⦄ := by
  apply WP.spec_mono (Composition.initial_refines seed decks)
  rintro initial ⟨hi,hg⟩ moves last pools htrace
  have hb : Budget initial (fun _ => ⟨0,0,0⟩) := by
    intro p
    have he := (hi.2.2 (TwoDeck.player p)).2.2.2.2.1
    change (TurnCleanup.seatAt initial p).board.val = [] at he
    simp [Projection,boardAt,he,lands,ready]
  obtain ⟨hd,hb,hr⟩ := history hg hb htrace
  have hspec := Composition.history_refines hg (erase moves)
  rw [hr] at hspec
  simp only [WP.spec_ok] at hspec
  refine ⟨hb,hr,hspec.1,?_,fun viewer => Composition.observation_refines hd viewer⟩
  intro p a hl
  apply WP.spec_mono (Composition.step_refines hd p a)
  intro r he
  exact he.1.1.mpr (legal hd hb hl)

theorem canonical_legal {decks g p a} (hg : InterfaceSafety.Domain decks g)
    (hl : InterfaceAPI.Legal g p a) : Legal g (Projection g) p a := by
  cases a <;> try exact hl
  case Cast i =>
    obtain ⟨ho,hp,actions,hm,ha⟩ := hl
    have hphase := Priority.menu_cast_main hm ha
    have d := DeploymentInvariant.domain hg.state.toInv hphase ho
    have hmenu : actions = DeploymentMenus.menu g := by
      rcases hphase with h | h <;> simpa [InterfaceMenu.Menu,ho,h] using hm
    obtain ⟨hi,c,hc,hn,hpay⟩ :=
      (DeploymentMenus.cast_mem g i (by simpa using d.hand_bound)).mp (hmenu ▸ ha)
    have hc' : (DeploymentAPI.seat g).hand.val[i.val]? = some c := by simpa using hc
    have hcolor := ManaView.hand_color hg.state.toInv hphase ho c (List.mem_of_getElem? hc')
    have hcost := (ManaObservation.payable_budget (boardAt g g.active) c hcolor).mp hpay
    exact ⟨ho,hp,hphase,c,hc',hn,by simpa [Projection] using hcost⟩

/-- Canonical successful histories have explicit-resource realizations as well;
the comparison is not just erasure of a preselected subset of game actions. -/
theorem expand_execution {decks g xs last} (hg : InterfaceSafety.Domain decks g)
    (run : DecisionTrace.Execution g xs last) :
    ∃ moves, erase moves = xs ∧ Trace g (Projection g) moves last (Projection last) := by
  induction run with
  | nil g => exact ⟨[],rfl,.nil g _⟩
  | @cons g a middle xs last hr tail ih =>
    have hs := Composition.step_refines hg g.actor a
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    have hm := ManaHistory.transition hg g.actor a
    rw [hr] at hm
    simp only [WP.spec_ok] at hm
    obtain ⟨moves,he,htrace⟩ := ih hs.2
    exact ⟨.act g.actor a :: moves,by simp [erase,he],
      .cons (.act (canonical_legal hg (hs.1.1.mp rfl)) hr (hm.1 True.intro)) htrace⟩

theorem initialized_complete (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ initial =>
      ∀ xs last, DecisionTrace.Execution initial xs last →
        ∃ moves, erase moves = xs ∧ Trace initial (fun _ => ⟨0,0,0⟩) moves last (Projection last) ⦄ := by
  apply WP.spec_mono (Composition.initial_refines seed decks)
  rintro initial ⟨hi,hg⟩ xs last run
  obtain ⟨moves,he,ht⟩ := expand_execution hg run
  refine ⟨moves,he,?_⟩
  have hz : Projection initial = fun _ => ⟨0,0,0⟩ := by
    funext p
    have hb := (hi.2.2 (TwoDeck.player p)).2.2.2.2.1
    change (TurnCleanup.seatAt initial p).board.val = [] at hb
    simp [Projection,boardAt,hb,lands,ready]
  rw [hz] at ht
  exact ht

theorem can_spend (s : ManaTrace.Resources) (n : Nat)
    (hn : n ≤ s.ready + s.floating) :
    ∃ t, ManaTrace.Expanded s [.spend n] t := by
  rcases s with ⟨l,r,f⟩
  refine ⟨⟨l,r-(n-f),f+(n-f)-n⟩,?_⟩
  apply ManaTrace.activate l r f (n-f) (by dsimp at hn; omega)
  exact .spend (by omega) (.nil _)

def NoSpend (es : List ManaTrace.Event) : Prop := ∀ n, .spend n ∉ es

theorem nonspending (s : ManaTrace.Resources) (es : List ManaTrace.Event) (h : NoSpend es) :
    ∃ t, ManaTrace.Expanded s es t := by
  induction es generalizing s with
  | nil => exact ⟨s,.nil s⟩
  | cons e es ih =>
    have ht : NoSpend es := by intro n hn; exact h n (by simp [hn])
    rcases s with ⟨l,r,f⟩
    cases e with
    | spend n => exact False.elim (h n (by simp))
    | boundary =>
      obtain ⟨t,he⟩ := ih ⟨l,r,0⟩ ht
      exact ⟨t,.boundary he⟩
    | land =>
      obtain ⟨t,he⟩ := ih ⟨l+1,r+1,f⟩ ht
      exact ⟨t,.land he⟩
    | untap =>
      obtain ⟨t,he⟩ := ih ⟨l,l,0⟩ ht
      exact ⟨t,.untap he⟩

theorem planning {decks g pools p a} (hg : InterfaceSafety.Domain decks g)
    (hl : Legal g pools p a) (after : Game) :
    ∀ q, ∃ t, ManaTrace.Expanded (pools q) (ManaHistory.events g a after q) t := by
  intro q
  cases a with
  | Cast i =>
    obtain ⟨ho,hp,hphase,c,hc,hn,hcost⟩ := hl
    have hec := List.getElem!_of_getElem? hc
    have hd := DeploymentInvariant.domain hg.state.toInv hphase ho
    simp only [ManaHistory.events]
    by_cases hq : q = g.actor
    · subst q
      simp only [↓reduceIte,hec,hd.actor]
      exact can_spend _ _ hcost
    · simp only [hq,↓reduceIte]
      exact ⟨_,.nil _⟩
  | Keep | Mulligan | Bottom _ | PlayLand _ | Pass | Attack _ | FinishAttacks | Block _ _ | FinishBlocks | Assign _ _ | AssignPlayer _ | Discard _ | Concede =>
    apply nonspending
    intro n
    simp only [ManaHistory.events,ManaHistory.cleanupEvents]
    try split_ifs
    all_goals simp

/-- Neither the successful Rust call nor a resource continuation in Step.act
is a hidden restriction: every independently legal explicit choice has both. -/
theorem step_total {decks g pools p a} (hg : InterfaceSafety.Domain decks g)
    (hb : Budget g pools) (hl : Legal g pools p a) :
    ∃ after next, Step g pools (.act p a) after next := by
  classical
  obtain ⟨⟨result,after⟩,hr,hs,hd⟩ := InterfaceClone.returns (Composition.step_refines hg p a)
  have hok : result = .Ok () := hs.1.mpr (legal hg hb hl)
  rw [hok] at hr
  have hp := planning hg hl after
  let next : Pools := fun q => Classical.choose (hp q)
  exact ⟨after,next,.act hl hr (fun q => Classical.choose_spec (hp q))⟩

theorem initialized_available (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ initial =>
      ∀ moves last pools, Trace initial (fun _ => ⟨0,0,0⟩) moves last pools →
        ∀ p a, Legal last pools p a → ∃ after next, Step last pools (.act p a) after next ⦄ := by
  apply WP.spec_mono (Composition.initial_refines seed decks)
  rintro initial ⟨hi,hg⟩ moves last pools htrace p a hl
  have hb : Budget initial (fun _ => ⟨0,0,0⟩) := by
    intro p
    have he := (hi.2.2 (TwoDeck.player p)).2.2.2.2.1
    change (TurnCleanup.seatAt initial p).board.val = [] at he
    simp [Projection,boardAt,he,lands,ready]
  obtain ⟨hd,hb,hr⟩ := history hg hb htrace
  exact step_total hd hb hl

end ManaExpanded
