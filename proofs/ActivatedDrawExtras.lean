import ActivatedMainWindows

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDrawExtras
open ActivatedWindowExtras

theorem fields (g r : Game) (extras : Extras g) (live : g.outcome = none)
    (boards : ∀ player, AdvancedSurvivors.board r player = AdvancedSurvivors.board g player)
    (life : ∀ player, (AdvancedResolve.seatAt r player).life = (AdvancedResolve.seatAt g player).life)
    (active : r.active = g.active) (combat : r.combat = g.combat)
    (ceiling : AdvancedClock.windowCeiling g ≤ AdvancedClock.windowCeiling r) : Extras r := by
  have refs : ∀ player id, ActivatedCombatMembership.Reference r player id ↔
      ActivatedCombatMembership.Reference g player id := by
    intro player id
    simp only [ActivatedCombatMembership.Reference,boards]
  refine ⟨?_,?_,?_,ActivatedAllocations.frame g r extras.zero combat⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simpa only [combat] using extras.combat.attackers
    · simpa only [combat,active,refs] using extras.combat.attackerRefs
    · simpa only [combat] using extras.combat.blockers
    · simpa only [combat,active,refs] using extras.combat.blockerRefs
    · simpa only [combat] using extras.combat.lengths
    · simpa only [combat] using extras.combat.history
  · intro _ player
    rw [life]
    exact le_trans (extras.life live player) ceiling
  · have one := boards .One
    have two := boards .Two
    intro i p hp
    fin_cases i
    · change p ∈ (AdvancedSurvivors.board r .One).val at hp
      rw [one] at hp
      exact extras.tight 0 p hp
    · change p ∈ (AdvancedSurvivors.board r .Two).val at hp
      rw [two] at hp
      exact extras.tight 1 p hp

theorem draw (g r : Game) (extras : Extras g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = none)
    (effect : TurnDraw.Effect g r) : Extras r := by
  have boards : ∀ player, AdvancedSurvivors.board r player = AdvancedSurvivors.board g player := by
    rcases effect with ⟨_,rfl⟩ | ⟨library,hand,c,_,_,rfl⟩
    · exact fun _ => rfl
    · intro player
      cases active : g.active <;> cases player <;>
        simp [AdvancedSurvivors.board,InteractionDraw.activeSeat,TwoDeck.atPlayer,TwoDeck.player,
          OpeningTransition.actorIndex,active,Array.set_val_eq]
  have life : ∀ player, (AdvancedResolve.seatAt r player).life = (AdvancedResolve.seatAt g player).life := by
    rcases effect with ⟨_,rfl⟩ | ⟨library,hand,c,_,_,rfl⟩
    · exact fun _ => rfl
    · intro player
      cases active : g.active <;> cases player <;>
        simp [AdvancedResolve.seatAt,InteractionDraw.activeSeat,TwoDeck.atPlayer,TwoDeck.player,
          OpeningTransition.actorIndex,active,Array.set_val_eq]
  apply fields g r extras live boards life
  · rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
  · rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
  · rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;>
      simp [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,phase,point]

@[step] theorem opened (g : Game) (extras : Extras g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = none) :
    Game.open_priority g .Draw ⦃ r => Extras r ⦄ := by
  simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
  apply fields g _ extras live
  · exact fun _ => rfl
  · exact fun _ => rfl
  · rfl
  · rfl
  · simp [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,phase,point]

#print axioms fields
#print axioms draw
#print axioms opened
end ActivatedDrawExtras
