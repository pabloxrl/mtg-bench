import SharedWindowProgress
import SharedTriggerProgress
import SharedInterfaceMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedWindowHistory
open SharedGlobal SharedProgressRank
noncomputable section

/-- A window action excludes concession and the second empty-stack pass that
advances the phase. These boundaries are handled by the phase/turn proof. -/
def Within (g : Game) (action : Action) : Prop :=
  action ≠ .Concede ∧ (TriggerOrder.owner g.triggers ≠ none ∨
    (InteractionInvariant.HasPriority g ∧
      (action = .Pass → g.priority.passed = false ∨ 0 < g.stack.length)))

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game) (h : Live decks g)
    (live : g.outcome = none) (action : Action) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : action ∈ actions.val)
    (within : Within g action) :
    Game.apply g g.actor action ⦃ r => withPass r.2 < withPass g ⦄ := by
  by_cases pending : TriggerOrder.owner g.triggers ≠ none
  · have offered := SharedTriggerMenu.legal (playerDecks decks) g h.state.toState live
        (SharedProtocol.actor g h.state.protocol pending)
    rw [menu,WP.spec_ok] at offered
    rcases offered.2 action member with concede | owned
    · exact False.elim (within.1 concede)
    · cases action <;> simp only [SharedTriggerCaptureMenu.Owned] at owned
      all_goals try contradiction
      case PlaceTrigger index targets =>
        exact SharedTriggerProgress.places decks g index targets actions h pending live menu member
      case RemoveUnplaceableTrigger index =>
        exact SharedTriggerProgress.removes decks g index actions h pending live menu member
  · have priority := within.2.resolve_left pending
    have batch := SharedInterfaceMenu.empty g (by simpa using pending)
    have ordered := SharedLegalMenu.from_core (playerDecks decks) g h.state.toCore batch live priority.1
    rw [menu,WP.spec_ok] at ordered
    exact SharedWindowProgress.accepted decks g h live priority.1 action actions menu member
      (by simpa only [ordered.2] using member) within.1 priority.2

/-- Each edge is an accepted call of the extracted public API from its initialized
invariant. This relation does not assume the ranking inequality. -/
def Step (decks : Fin 2 → cards.Deck) (g r : Game) : Prop :=
  ∃ (action : Action) (actions : alloc.vec.Vec Action),
    Live decks g ∧ g.outcome = none ∧ Game.legal_actions g = .ok actions ∧
    action ∈ actions.val ∧ Within g action ∧ Game.apply g g.actor action = .ok (.Ok (),r)

theorem decreases (decks : Fin 2 → cards.Deck) (g r : Game) (h : Step decks g r) :
    withPass r < withPass g := by
  obtain ⟨action,actions,before,live,menu,member,within,actual⟩ := h
  have proof := accepted decks g before live action actions menu member within
  rw [actual,WP.spec_ok] at proof
  exact proof

inductive History (decks : Fin 2 → cards.Deck) : Game → Nat → Game → Prop
  | nil (g : Game) : History decks g 0 g
  | cons {g middle r : Game} {n : Nat} : Step decks g middle → History decks middle n r →
      History decks g (n+1) r

theorem length_bound {decks : Fin 2 → cards.Deck} {g r : Game} {n : Nat}
    (h : History decks g n r) : n + withPass r ≤ withPass g := by
  induction h with
  | nil g => omega
  | cons step tail ih =>
    have decrease := decreases _ _ _ step
    omega

/-- Repeatable activations and trigger placement cannot yield an unbounded
sequence inside one priority window. No runtime step cap is introduced. -/
theorem bounded {decks : Fin 2 → cards.Deck} {g r : Game} {n : Nat}
    (before : Live decks g) (h : History decks g n r) : n ≤ 36961 := by
  have rank := (SharedProgressRank.bounded (playerDecks decks) g before.state.toSpending).2
  have length := length_bound h
  omega

#print axioms accepted
#print axioms decreases
#print axioms length_bound
#print axioms bounded
end
end SharedWindowHistory
