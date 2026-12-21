import CombatState

namespace CombatState
open TwoDeck DeploymentState

def ready (s : State) : State := {s with phase := .damage, actor := s.active}

theorem ready_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .block ∨ s.phase = .damage) (point : s.priorityPoint = none) (ho : s.outcome = none)
    (hpending : ∃ c ∈ s.combat, c.blockers ≠ [] ∧
      ∃ a ∈ (s.seats s.active).board, a.id = c.attacker ∧ dealsDamage s a = true ∧ c.assignedPlayer + c.assigned.sum < combatPower a) :
    Valid decks (ready s) := by
  have hentries : ∀ c ∈ s.combat, Entry (ready s) c := by
    intro c hc
    have he := entries h c hc
    exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,by simp [ready],by simp [ready]⟩
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,empty,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  have hsettled := (h14 (by rcases hp with hp | hp <;> simp [hp])
    (by rcases hp with hp | hp <;> simp [hp])).1
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,priority,?_,stacked,?_,?_,h17,h18,hentries,?_,?_⟩
  all_goals simp_all [ready, dealsDamage]
  all_goals rcases hp with hp | hp <;> simp_all

end CombatState
