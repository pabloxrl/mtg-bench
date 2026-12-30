import ManaHistory

open Aeneas Aeneas.Std mtg_engine
namespace ManaCompact
open ManaGame ManaHistory

/-- The upper-budget abstraction defers basic-land activation while retaining
    a separate expiring balance for produced mana. It is not a runtime state. -/
abbrev Compact := ManaAbilityTrace.Collapsed

export ManaAbilityTrace (unique)

theorem append {s es mid fs last} (h : Compact s es mid) (k : Compact mid fs last) :
    Compact s (es ++ fs) last := by
  induction h with
  | nil => exact k
  | spend hn h ih => exact .spend hn (ih k)
  | boundary h ih => exact .boundary (ih k)
  | land h ih => exact .land (ih k)
  | untap h ih => exact .untap (ih k)
  | produce h ih => exact .produce (ih k)

/-- Canonical endpoints dominate each expanded realization of the same events,
    including produced credit, payments, waste and expiration boundaries. -/
theorem dominates {s canonical es t last}
    (hl : s.lands = canonical.lands) (hb : s.ready + s.floating ≤ canonical.ready)
    (expanded : ManaAbilityTrace.Expanded s es t) (compact : Compact canonical es last) :
    t.lands = last.lands ∧ t.ready + t.floating ≤ last.ready + last.floating := by
  have initial : ManaAbilityTrace.Dominates s canonical := ⟨hl,by omega,by omega⟩
  obtain ⟨bound,run,domination⟩ := ManaAbilityTrace.erase expanded canonical initial
  have equal := unique run compact
  rw [equal] at domination
  exact ⟨domination.1,domination.2.2⟩

/-- Actual finite histories have an exact resource trace and a collapsed upper
    budget. Source IDs, payments, targets and passes remain in the typed calls. -/
theorem history {decks g} (h : InterfaceSafety.Domain decks g)
    (ready : InteractionResourceQuiet.Ready g) (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ last => InterfaceSafety.Domain decks last ∧
      ∃ es, Labeled g xs es last ∧ ∀ p,
        ManaAbilityTrace.Expanded (Projection g p) (es p) (Projection last p) ∧
        ∃ budget, Compact ⟨(Projection g p).lands,(Projection g p).ready + (Projection g p).floating,0⟩
          (es p) budget ∧ (Projection last p).lands = budget.lands ∧
          (Projection last p).ready + (Projection last p).floating ≤ budget.ready + budget.floating ⦄ := by
  apply WP.spec_mono (ManaHistory.history h ready xs)
  rintro last ⟨domain,es,labeled,physical⟩
  refine ⟨domain,es,labeled,?_⟩
  intro p
  obtain ⟨budget,run,bound⟩ := ManaAbilityTrace.erase (physical p)
    ⟨(Projection g p).lands,(Projection g p).ready + (Projection g p).floating,0⟩
    ⟨rfl,by dsimp; omega,by simp⟩
  exact ⟨physical p,budget,run,bound.1,bound.2.2⟩

/-- Actual observations retain their physical pool; the canonical endpoint is
    only an upper budget, with expiring credit kept separate from land capacity. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) (viewer : Player) :
    (do let initial ← Game.new seed decks
        let last ← InterfaceReplay.replay initial xs
        let o ← Game.observe last viewer
        .ok (last,o)) ⦃ r =>
      ∃ initial es, Composition.Initial seed decks initial ∧ Labeled initial xs es r.1 ∧
        Composition.ObservationSpec r.1 viewer r.2 ∧
        ∀ p, ManaAbilityTrace.Expanded ⟨0,0,0⟩ (es p) (ManaHistory.observed r.2 p) ∧
          ∃ budget, Compact ⟨0,0,0⟩ (es p) budget ∧
            (ManaHistory.observed r.2 p).lands = budget.lands ∧
            (ManaHistory.observed r.2 p).ready + (ManaHistory.observed r.2 p).floating ≤ budget.ready + budget.floating ∧
            ∀ physical, ManaAbilityTrace.Expanded ⟨0,0,0⟩ (es p) physical →
              physical.lands = budget.lands ∧ physical.ready + physical.floating ≤ budget.ready + budget.floating ⦄ := by
  apply WP.spec_mono (ManaHistory.initialized_observation seed decks legacy xs viewer)
  rintro r ⟨initial,es,init,labeled,physical,observation⟩
  refine ⟨initial,es,init,labeled,observation,?_⟩
  intro p
  obtain ⟨budget,collapsed,bound⟩ := ManaAbilityTrace.erase (physical p) ⟨0,0,0⟩ ⟨rfl,by decide,by decide⟩
  refine ⟨physical p,budget,collapsed,bound.1,bound.2.2,?_⟩
  intro alternative trace
  exact dominates rfl (by decide) trace collapsed

#print axioms initialized
end ManaCompact
