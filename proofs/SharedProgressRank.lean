import SharedSpendingCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedProgressRank
noncomputable section

/-- Future captures exclude events already pending or represented by captured
stack objects. This separates creation credit from placement/resolution work. -/
def futureStack (xs : List StackSpell) : Nat :=
  (xs.map (fun s => if s.ability.isNone then EventCapacity.card s.card else 0)).sum

def futureEvents (g : Game) : Nat :=
  EventCapacity.seat g.seats.val[0] + EventCapacity.seat g.seats.val[1] + futureStack g.stack.val

/-- Candidate within-window measure. A bounded measure alone is not progress:
strict decrease and the phase/turn composition must be proved separately. -/
def priority (g : Game) : Nat :=
  30 * TokenCapacity.remaining g + 20 * futureEvents g +
  12 * (SharedPotential.unspent g.seats.val[0] + SharedPotential.unspent g.seats.val[1]) +
  10 * g.stack.length + 11 * g.triggers.pending.length +
  3 * (ActivatedPotential.total g.mana.val[0] + ActivatedPotential.total g.mana.val[1])

def withPass (g : Game) : Nat := 2 * priority g + if g.priority.passed then 0 else 1

theorem stack_le (xs : List StackSpell) :
    futureStack xs ≤ (xs.map EventCapacity.stack).sum := by
  induction xs with
  | nil => simp [futureStack]
  | cons s xs ih =>
    simp only [futureStack,List.map_cons,List.sum_cons] at ih ⊢
    cases h : s.ability <;> simp only [h,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,EventCapacity.stack] <;> omega

theorem future_le (g : Game) : futureEvents g ≤ EventCapacity.remaining g := by
  have h := stack_le g.stack.val
  unfold futureEvents EventCapacity.remaining
  omega

theorem bounded (decks : Player → cards.Deck) (g : Game) (h : SharedSpendingCore.Core decks g) :
    priority g ≤ 18480 ∧ withPass g ≤ 36961 := by
  have tokens : TokenCapacity.remaining g ≤ 240 := by
    have bound := h.resources.2.1
    unfold TokenCapacity.Budget at bound
    omega
  have future : futureEvents g ≤ 80 := (future_le g).trans h.events
  have stack := (SharedPotential.capacity g h.spending h.events h.resources.2.1).1
  have pending := EventCapacity.pending g h.events
  have allocation : g.next_id.val ≤ 240 := by
    have bound := h.resources.2.1
    unfold TokenCapacity.Budget at bound
    omega
  have spending := h.spending
  unfold SharedPotential.Budget SharedPotential.potential at spending
  have unspent : SharedPotential.unspent g.seats.val[0] + SharedPotential.unspent g.seats.val[1] ≤ 320 := by omega
  have mana : ActivatedPotential.total g.mana.val[0] + ActivatedPotential.total g.mana.val[1] ≤ 320 := by omega
  have bound : priority g ≤ 18480 := by unfold priority; omega
  refine ⟨bound,?_⟩
  unfold withPass
  split <;> omega

#print axioms stack_le
#print axioms future_le
#print axioms bounded
end
end SharedProgressRank
