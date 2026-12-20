import ManaHistory

open Aeneas Aeneas.Std mtg_engine
namespace ManaCompact
open ManaGame ManaHistory

/-- The legacy collapsed resource language is an upper-budget abstraction only.
It is not the runtime transition: explicit activation and pool expiration can
leave the actual game with fewer resources. Full typed calls remain in Labeled. -/
def Compact (s : ManaTrace.Resources) (es : List ManaTrace.Event) (t : ManaTrace.Resources) : Prop :=
  ManaTrace.Collapsed s.lands s.ready es t.lands t.ready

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

/-- Every actual finite history has the exact physical resource trace and a
collapsed upper budget. Source IDs, payments and target choices stay in xs. -/
theorem history {decks g} (h : InterfaceSafety.Domain decks g)
    (quiet : InteractionResourceQuiet.Quiet g) (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ last => InterfaceSafety.Domain decks last ∧
      ∃ es, Labeled g xs es last ∧ ∀ p,
        ManaTrace.Expanded (Projection g p) (es p) (Projection last p) ∧
        ∃ budget, Compact ⟨(Projection g p).lands,(Projection g p).ready + (Projection g p).floating,0⟩
          (es p) ⟨(Projection last p).lands,budget,0⟩ ∧
          (Projection last p).ready + (Projection last p).floating ≤ budget ⦄ := by
  apply WP.spec_mono (ManaHistory.history h quiet xs)
  rintro last ⟨domain,es,labeled,physical⟩
  refine ⟨domain,es,labeled,?_⟩
  intro p
  exact ⟨physical p,ManaTrace.erase (physical p) _ (Nat.le_refl _)⟩

/-- Actual initialized observations retain their physical pool. The collapsed
endpoint is a separately named upper budget; it is never substituted for an
observed state or used to hide a live reference decision. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) (viewer : Player) :
    (do let initial ← Game.new seed decks
        let last ← InterfaceReplay.replay initial xs
        let o ← Game.observe last viewer
        .ok (last,o)) ⦃ r =>
      ∃ initial es, Composition.Initial seed decks initial ∧ Labeled initial xs es r.1 ∧
        Composition.ObservationSpec r.1 viewer r.2 ∧
        ∀ p, ManaTrace.Expanded ⟨0,0,0⟩ (es p) (ManaHistory.observed r.2 p) ∧
          ∃ budget, Compact ⟨0,0,0⟩ (es p) ⟨(ManaHistory.observed r.2 p).lands,budget,0⟩ ∧
            (ManaHistory.observed r.2 p).ready + (ManaHistory.observed r.2 p).floating ≤ budget ∧
            ∀ physical, ManaTrace.Expanded ⟨0,0,0⟩ (es p) physical →
              physical.lands = (ManaHistory.observed r.2 p).lands ∧
              physical.ready + physical.floating ≤ budget ⦄ := by
  apply WP.spec_mono (ManaHistory.initialized_observation seed decks xs viewer)
  rintro r ⟨initial,es,init,labeled,physical,observation⟩
  refine ⟨initial,es,init,labeled,observation,?_⟩
  intro p
  obtain ⟨budget,collapsed,bound⟩ := ManaTrace.erase (physical p) 0 (by decide)
  refine ⟨physical p,budget,collapsed,bound,?_⟩
  intro alternative trace
  exact dominates (last := ⟨(ManaHistory.observed r.2 p).lands,budget,0⟩) rfl (by decide) trace collapsed

end ManaCompact
