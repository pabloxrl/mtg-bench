import ManaExpanded

open Aeneas Aeneas.Std mtg_engine
namespace PrioritySpell

/-- The non-mana payload while a vanilla creature spell is on the stack.
Basic-land activation flags are represented by ManaExpanded's resource pools;
this retains the canonical board representative used by the extracted API. -/
structure Pending where
  card : cards.Card
  hand : List cards.Card
  board : List Permanent

def Announce (g : Game) (i : Usize) (ids : List Nat) (s : Pending) : Prop :=
  s.card = (DeploymentAPI.seat g).hand.val[i.val]! ∧
  s.hand = (DeploymentAPI.seat g).hand.val.eraseIdx i.val ∧
  s.board = Deployment.tapped (DeploymentAPI.seat g).board.val ids

/-- Resolution enters exactly the pending card, with fresh ID, no damage,
untapped and sick; all other fields are the surrounding game's unchanged frame. -/
def Resolve (g : Game) (s : Pending) (after : Game) : Prop :=
  ∃ hand board next,
    hand.val = s.hand ∧ board.val = s.board ++ [DeploymentAPI.entry g s.card] ∧
    next.val = g.next_id.val + 1 ∧
    after = {g with
      seats := g.seats.set (OpeningTransition.actorIndex g.actor) {DeploymentAPI.seat g with hand,board}
      next_id := next}

/-- Structural deployment is exactly announcement followed by resolution.
These relations contain no extracted transition call. The actual-call bridge
below supplies the independently proved deployment effect. -/
theorem decomposition (g : Game) (i : Usize) (ids : List Nat) (after : Game) :
    DeploymentAPI.Effect g i false ids after ↔
      ∃ s, Announce g i ids s ∧ Resolve g s after := by
  constructor
  · rintro ⟨hand,board,next,hh,hb,hn,ha⟩
    refine ⟨⟨(DeploymentAPI.seat g).hand.val[i.val]!,
      (DeploymentAPI.seat g).hand.val.eraseIdx i.val,
      Deployment.tapped (DeploymentAPI.seat g).board.val ids⟩,⟨rfl,rfl,rfl⟩,
      hand,board,next,hh,hb,hn,?_⟩
    simpa using ha
  · rintro ⟨s,⟨hc,hh,hb⟩,hand,board,next,hhand,hboard,hn,ha⟩
    refine ⟨hand,board,next,hhand.trans hh,?_,hn,?_⟩
    · rw [hboard,hb,hc]
    · simpa using ha

def window (g : Game) (pools : ManaExpanded.Pools) : Priority.Window :=
  ⟨g.active,false,(pools .One).ready,(pools .Two).ready,false⟩

def afterWindow (pools : ManaExpanded.Pools) (es : List Priority.Event)
    (t : Priority.Window) : ManaExpanded.Pools := fun p =>
  ⟨(pools p).lands,Priority.reserve t p,
    (pools p).floating + Priority.spent (Priority.actors es) p⟩

theorem reserve (g : Game) (pools : ManaExpanded.Pools) (p : Player) :
    Priority.reserve (window g pools) p = (pools p).ready := by cases p <;> rfl

/-- A quiet priority window changes only explicit mana resources. Its activations
preserve effective budget, even when they interrupt a consecutive-pass pair. -/
theorem budget_window {g pools es t} (hb : ManaExpanded.Budget g pools)
    (ht : Priority.Trace (window g pools) es t) :
    ManaExpanded.Budget g (afterWindow pools es t) := by
  intro p
  have hc := Priority.resource_count ht p
  rw [reserve] at hc
  have hp := hb p
  exact ⟨hp.1,by dsimp only [afterWindow]; omega⟩

theorem bounded {decks g pools es t} (hg : InterfaceSafety.Domain decks g)
    (hb : ManaExpanded.Budget g pools) (ht : Priority.Trace (window g pools) es t) :
    es.length ≤ 162 := by
  have hcount := Priority.length_bound ht
  have h1 := (hb .One).2
  have h2 := (hb .Two).2
  have hr : ∀ p, (ManaGame.Projection g p).ready ≤ 40 := by
    intro p
    change ManaGame.ready (ManaGame.boardAt g p) ≤ 40
    rw [ManaGame.ready_scanned]
    exact Priority.ready_bound hg p
  have hr1 := hr .One
  have hr2 := hr .Two
  simp only [Priority.fuel,window,Bool.false_eq_true,↓reduceIte] at hcount
  omega

/-- Every closed quiet response window after a reachable cast admits the same
structural resolution. Explicit mana survives with its exact changed pool. All
future legal instrumented histories still erase to actual complete game states
and exact authorized observations. No invariant is supplied per move. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ initial =>
      ∀ past g pools, ManaExpanded.Trace initial (fun _ => ⟨0,0,0⟩) past g pools →
        ∀ actor i, ManaExpanded.Legal g pools actor (.Cast i) →
          Game.apply g actor (.Cast i) ⦃ r => r.1 = .Ok () ∧
            (∃ ids s, Announce g i ids s ∧ Resolve g s r.2) ∧
            (∀ p, ¬ Priority.CastTiming g.active p g.phase 1) ∧
            ∀ next : ManaExpanded.Pools,
              (∀ p, ManaTrace.Expanded (pools p) (ManaHistory.events g (.Cast i) r.2 p) (next p)) →
              ∀ es t, Priority.Trace (window r.2 next) es t → t.closed = true →
                es.length ≤ 162 ∧
                ∀ future last final, ManaExpanded.Trace r.2 (afterWindow next es t) future last final →
                  InterfaceReplay.replay r.2 (ManaExpanded.erase future) = .ok last ∧
                  (∀ p a, ManaExpanded.Legal last final p a →
                    ∃ after resources, ManaExpanded.Step last final (.act p a) after resources) ∧
                  (∀ viewer, Game.observe last viewer ⦃ o => Composition.ObservationSpec last viewer o ⦄) ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initial_refines seed decks)
  rintro initial ⟨hi,hinit⟩ past g pools htrace actor i hl
  have hzero : ManaExpanded.Budget initial (fun _ => ⟨0,0,0⟩) := by
    intro p
    have hb := (hi.2.2 (TwoDeck.player p)).2.2.2.2.1
    change (TurnCleanup.seatAt initial p).board.val = [] at hb
    simp [ManaGame.Projection,ManaGame.boardAt,hb,ManaGame.lands,ManaGame.ready]
  obtain ⟨hg,hbudget,hreplay⟩ := ManaExpanded.history hinit hzero htrace
  apply WP.spec_mono (WP.spec_and (Composition.step_refines hg actor (.Cast i))
    (ManaCompact.transition hg actor (.Cast i)))
  rintro r ⟨⟨hs,hd⟩,hcanonical⟩
  have hok := hs.1.mpr (ManaExpanded.legal hg hbudget hl)
  obtain ⟨ids,hpay,he⟩ := hs.2.2 hok
  obtain ⟨s,hann,hres⟩ := (decomposition g i ids r.2).mp he
  refine ⟨hok,⟨ids,s,hann,hres⟩,?_,?_⟩
  · intro p
    exact Priority.no_quiet_cast g.active p g.phase 1 (Or.inr (by decide))
  · intro next hnext es t ht hclosed
    have hb : ManaExpanded.Budget r.2 next := by
      intro p
      exact ManaCompact.dominates (hbudget p).1 (hbudget p).2 (hnext p) (hcanonical.1 hok p)
    have hw := budget_window hb ht
    refine ⟨bounded hd hb ht,?_⟩
    intro future last final hf
    obtain ⟨hfinal,hresources,herase⟩ := ManaExpanded.history hd hw hf
    exact ⟨herase,fun p a ha => ManaExpanded.step_total hfinal hresources ha,
      fun viewer => Composition.observation_refines hfinal viewer⟩

end PrioritySpell
