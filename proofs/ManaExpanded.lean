import ManaCompact
import DecisionTrace

open Aeneas Aeneas.Std mtg_engine
namespace ManaExpanded
open ManaGame

/-- Resource instrumentation of the actual engine, including its floating pools.
Colors, source identities, payments and targets remain in Game and typed calls. -/
abbrev Pools := Player → ManaTrace.Resources

def Budget (g : Game) (pools : Pools) : Prop := ∀ p, pools p = Projection g p

def Legal (g : Game) (_pools : Pools) (actor : Player) (a : Action) : Prop :=
  InterfaceAPI.Legal g actor a

inductive Move where
  | act (p : Player) (a : Action)

/-- Every activation is an actual typed action with a source ID. This trace has
no ghost taps: its resource obligation is derived from the extracted call. -/
inductive Step : Game → Pools → Move → Game → Pools → Prop where
  | act {g pools p a after} : Legal g pools p a →
      Game.apply g p a = .ok (.Ok (),after) →
      (∀ q, ManaAbilityTrace.Expanded (pools q) (ManaHistory.events g a after q) (Projection after q)) →
      Step g pools (.act p a) after (Projection after)

inductive Trace : Game → Pools → List Move → Game → Pools → Prop where
  | nil (g pools) : Trace g pools [] g pools
  | cons {g pools move middle next moves last final} : Step g pools move middle next →
      Trace middle next moves last final → Trace g pools (move::moves) last final

/-- Erasure removes the instrumentation wrapper only, retaining every activation,
source ID, explicit payment, target list and pass in the actual replay. -/
def erase : List Move → List (Player × Action)
  | [] => []
  | .act p a :: moves => (p,a)::erase moves

theorem legal {decks g pools p a} (_hg : InterfaceSafety.Domain decks g)
    (_hb : Budget g pools) (hl : Legal g pools p a) : InterfaceAPI.Legal g p a := hl

theorem preserves {decks g pools move after next} (hg : InterfaceSafety.Domain decks g)
    (quiet : InteractionResourceQuiet.Ready g) (_hb : Budget g pools)
    (h : Step g pools move after next) :
    InterfaceSafety.Domain decks after ∧ InteractionResourceQuiet.Ready after ∧ Budget after next := by
  cases h with
  | act legal actual resources =>
    rename_i p a
    have checked := Composition.step_refines hg p a
    have retained := InteractionResourceQuiet.preserves_ready hg quiet p a
    rw [actual,WP.spec_ok] at checked retained
    exact ⟨checked.2,retained,fun _ => rfl⟩

theorem history {decks g pools moves last final} (hg : InterfaceSafety.Domain decks g)
    (quiet : InteractionResourceQuiet.Ready g) (hb : Budget g pools)
    (h : Trace g pools moves last final) :
    InterfaceSafety.Domain decks last ∧ InteractionResourceQuiet.Ready last ∧ Budget last final ∧
      InterfaceReplay.replay g (erase moves) = .ok last := by
  induction h with
  | nil g pools => exact ⟨hg,quiet,hb,rfl⟩
  | @cons g pools move middle next moves last final first tail ih =>
    obtain ⟨middleDomain,middleQuiet,middleBudget⟩ := preserves hg quiet hb first
    obtain ⟨lastDomain,lastQuiet,lastBudget,replay⟩ := ih middleDomain middleQuiet middleBudget
    refine ⟨lastDomain,lastQuiet,lastBudget,?_⟩
    cases first with
    | act legal actual resources =>
      simp only [erase,InterfaceReplay.replay,actual,bind_ok]
      exact replay

theorem initial_budget {seed decks g} (initial : Composition.Initial seed decks g) :
    Budget g (fun _ => ⟨0,0,0⟩) := by
  intro p
  have board := (initial.2.2 (TwoDeck.player p)).2.2.2.2.1
  have pools := initial.2.1
  rcases pools with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pools⟩
  have zero : InteractionResources.pool g p = List.replicate 6 0 := by
    simp [InteractionResources.pool,InteractionMana.amounts,pools (TwoDeck.player p)]
  change (TurnCleanup.seatAt g p).board.val = [] at board
  simp only [Projection,boardAt,board,lands,ready,List.filter_nil,List.length_nil,zero]
  rfl

/-- Initialized instrumentation preserves the whole actual game and authorized
observations. Its legality condition is exactly the independent actual menu. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks))) :
    Game.new seed decks ⦃ initial =>
      ∀ moves last pools, Trace initial (fun _ => ⟨0,0,0⟩) moves last pools →
        Budget last pools ∧ InterfaceReplay.replay initial (erase moves) = .ok last ∧
        Composition.History initial (erase moves) last ∧
        (∀ p a, Legal last pools p a → Game.apply last p a ⦃ r => r.1 = .Ok () ⦄) ∧
        (∀ viewer, Game.observe last viewer ⦃ o => Composition.ObservationSpec last viewer o ⦄) ⦄ := by
  apply WP.spec_mono (Composition.initial_refines seed decks legacy)
  rintro initial ⟨hi,hg⟩ moves last pools trace
  obtain ⟨domain,quiet,budget,replay⟩ := history hg (InteractionResourceQuiet.initial_ready hi) (initial_budget hi) trace
  have specified := Composition.history_refines hg (erase moves)
  rw [replay,WP.spec_ok] at specified
  refine ⟨budget,replay,specified.1,?_,fun viewer => Composition.observation_refines domain viewer⟩
  intro p a legal
  apply WP.spec_mono (Composition.step_refines domain p a)
  exact fun r spec => spec.1.1.mpr legal

/-- Every independently legal choice has a concrete actual call and the exact
physical resource continuation. This includes arbitrary legal activation timing. -/
theorem step_total {decks g pools p a} (hg : InterfaceSafety.Domain decks g)
    (quiet : InteractionResourceQuiet.Ready g) (budget : Budget g pools)
    (legal : Legal g pools p a) : ∃ after next, Step g pools (.act p a) after next := by
  obtain ⟨⟨result,after⟩,actual,spec⟩ := InterfaceClone.returns (Composition.step_refines hg p a)
  have accepted : result = .Ok () := spec.1.1.mpr legal
  subst result
  have resources := ManaHistory.transition hg quiet p a
  rw [actual,WP.spec_ok] at resources
  refine ⟨after,Projection after,.act legal actual ?_⟩
  intro q
  rw [budget q]
  exact resources.1 rfl q

theorem expand_execution {decks g xs last} (hg : InterfaceSafety.Domain decks g)
    (quiet : InteractionResourceQuiet.Ready g) (run : DecisionTrace.Execution g xs last) :
    ∃ moves, erase moves = xs ∧ Trace g (Projection g) moves last (Projection last) := by
  induction run with
  | nil g => exact ⟨[],rfl,.nil g _⟩
  | @cons g a middle xs last actual tail ih =>
    have checked := Composition.step_refines hg g.actor a
    have retained := InteractionResourceQuiet.preserves_ready hg quiet g.actor a
    have resources := ManaHistory.transition hg quiet g.actor a
    rw [actual,WP.spec_ok] at checked retained resources
    obtain ⟨moves,labels,trace⟩ := ih checked.2 retained
    refine ⟨.act g.actor a::moves,?_,.cons (.act (checked.1.1.mp rfl) actual (resources.1 rfl)) trace⟩
    simp only [erase,labels]

theorem initialized_complete (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks))) :
    Game.new seed decks ⦃ initial => ∀ xs last, DecisionTrace.Execution initial xs last →
      ∃ moves, erase moves = xs ∧ Trace initial (fun _ => ⟨0,0,0⟩) moves last (Projection last) ⦄ := by
  apply WP.spec_mono (Composition.initial_refines seed decks legacy)
  rintro initial ⟨hi,hg⟩ xs last run
  obtain ⟨moves,labels,trace⟩ := expand_execution hg (InteractionResourceQuiet.initial_ready hi) run
  have zero : Projection initial = fun _ => ⟨0,0,0⟩ := funext (fun p => (initial_budget hi p).symm)
  rw [zero] at trace
  exact ⟨moves,labels,trace⟩

theorem initialized_available (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks))) :
    Game.new seed decks ⦃ initial =>
      ∀ moves last pools, Trace initial (fun _ => ⟨0,0,0⟩) moves last pools →
        ∀ p a, Legal last pools p a → ∃ after next, Step last pools (.act p a) after next ⦄ := by
  apply WP.spec_mono (Composition.initial_refines seed decks legacy)
  rintro initial ⟨hi,hg⟩ moves last pools trace p a legal
  obtain ⟨domain,quiet,budget,replay⟩ := history hg (InteractionResourceQuiet.initial_ready hi) (initial_budget hi) trace
  exact step_total domain quiet budget legal

end ManaExpanded
