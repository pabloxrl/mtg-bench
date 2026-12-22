import ActivatedOpeningClosure

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFlow

def Quiet (phase : Phase) : Prop :=
  phase = .Mulligan ∨ phase = .Bottom ∨ phase = .Main1 ∨ phase = .Main2 ∨ phase = .Cleanup

/-- Turn control conditions are initialized and tracked separately from card
    resources. They connect the phase-specific transition contracts. -/
structure Valid (g : Game) : Prop where
  compatible : InteractionControl.Compatible g
  positive : 1 ≤ g.turn.val
  quiet : Quiet g.phase → g.combat.val = []
  stack : ¬ InteractionInvariant.HasPriority g → g.stack.val = []
  mana : ¬ InteractionInvariant.HasPriority g →
    ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0
  activeActor : g.priority_point = none →
    (g.phase = .Attack ∨ g.phase = .Damage ∨ g.phase = .Cleanup) → g.actor = g.active
  blockActor : g.priority_point = none → g.phase = .Block → g.actor = Foundation.other g.active
  snapshot : g.first_damage_step = true → g.early_participants.val ≠ []

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Valid g := by
  refine ⟨InteractionControl.opening h,by have := h.turn; omega,fun _ => h.combat,fun _ => h.stack,?_,?_,?_,h.first_snapshot⟩
  · intro _ i
    have one := h.mana .one
    have two := h.mana .two
    change g.mana.val[0].amounts.val = List.replicate 6 0#u16 at one
    change g.mana.val[1].amounts.val = List.replicate 6 0#u16 at two
    fin_cases i
    · simp [InteractionMana.amounts,one]
    · simp [InteractionMana.amounts,two]
  · intro _ phase
    have stage := h.stage
    rcases phase with phase | phase | phase <;> simp [OpeningInvariant.Stage,phase] at stage
  · intro _ phase
    have stage := h.stage
    simp [OpeningInvariant.Stage,phase] at stage

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Valid g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h => opening (OpeningRound.get decks) g h

theorem priority_frame (g r : Game) (valid : Valid g) (priority : InteractionInvariant.HasPriority g)
    (phase : r.phase = g.phase) (point : r.priority_point = g.priority_point)
    (turn : r.turn = g.turn) (combat : g.combat.val = [] → r.combat.val = [])
    (first : r.first_damage_step = g.first_damage_step) (early : r.early_participants = g.early_participants) : Valid r := by
  have hasPriority : InteractionInvariant.HasPriority r := by
    simpa only [InteractionInvariant.HasPriority,phase,point] using priority
  have noDecision : r.priority_point = none →
      ¬ (r.phase = .Attack ∨ r.phase = .Damage ∨ r.phase = .Cleanup ∨ r.phase = .Block) := by
    intro noPoint
    have main : r.phase = .Main1 ∨ r.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,noPoint] using hasPriority
    rcases main with main | main <;> simp [main]
  refine ⟨⟨?_,?_⟩,by simpa only [turn] using valid.positive,?_,
    fun absent => False.elim (absent hasPriority),fun absent => False.elim (absent hasPriority),?_,?_,?_⟩
  · unfold InteractionControl.Window at *
    rw [point,phase,first]
    exact valid.compatible.window
  · intro noPoint closed
    have main : r.phase = .Main1 ∨ r.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,noPoint] using hasPriority
    rcases main with main | main <;> simp [main] at closed
  · intro quiet
    exact combat (valid.quiet (phase ▸ quiet))
  · intro noPoint closed
    exact False.elim (noDecision noPoint (by rcases closed with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))))
  · intro noPoint block
    exact False.elim (noDecision noPoint (Or.inr (Or.inr (Or.inr block))))
  · simpa only [first,early] using valid.snapshot

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (valid : Valid g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply WP.spec_mono (ActivatedPriorityActions.accepted_nonpass decks g domain priority live action member notpass)
  intro r h
  have frame := h.2.2
  exact ⟨h.1,priority_frame g r.2 valid priority frame.phase frame.point frame.turn (fun empty => by rw [frame.combat,empty]) frame.first frame.early⟩

#print axioms opening
#print axioms initialized
#print axioms priority_frame
#print axioms announces
end ActivatedFlow
