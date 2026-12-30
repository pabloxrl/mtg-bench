import SharedBeginDamage
import SharedDamageReadiness
import SharedPriorityWindows
import SharedCombatExtension

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageEntry

 def entering (g : Game) : Game := {g with phase := .Damage, priority_point := none}

@[step] theorem begins (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (empty : g.stack.val = []) (pending : g.triggers.pending.val = [])
    (reset : g.priority = ⟨g.active,g.active,false⟩) (actor : g.actor = g.active)
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.begin_damage (entering g) ⦃ r => SharedTurnCore.Core decks r ∧ SharedCombatMembership.Valid r ∧
      (r.first_damage_step = true → r.early_participants.val ≠ []) ∧
      r = {entering g with early_participants := r.early_participants,first_damage_step := !r.early_participants.val.isEmpty} ⦄ := by
  have geometry := SharedCombatGeometry.bound g before.resources.1 (by have := before.recipe.1; omega) combat
  have basic := SharedCombatDomain.blockers decks g before.toRecipe
  apply WP.spec_mono (SharedBeginDamage.begin_damage (entering g) geometry.combat basic.boards basic.unique basic.cards geometry.blockers)
  rintro r ⟨participants,state⟩
  have seats : r.seats = g.seats := by rw [state]; rfl
  have turn : r.turn = g.turn := by rw [state]; rfl
  have pointR : r.priority_point = none := by rw [state]; rfl
  have phaseR : r.phase = .Damage := by rw [state]; rfl
  have life : SharedExactClock.WindowValid r := by
    intro player
    have bound := before.clock player
    simp only [SharedExactClock.windowCeiling,point,SharedExactClock.ceiling,phase,SharedExactClock.allowance] at bound
    change (AdvancedResolve.seatAt r player).life.val ≤ SharedExactClock.windowCeiling r
    simp only [SharedExactClock.windowCeiling,pointR,SharedExactClock.ceiling,turn,AdvancedResolve.seatAt,seats]
    change (AdvancedResolve.seatAt g player).life.val ≤ _
    omega
  have priority := SharedPriorityWindows.reset decks g r before.toPriority empty seats
    (by rw [state]; rfl) (by rw [state]; rfl) (by rw [state]; rfl)
    (by rw [state]; exact SharedPriorityWindows.no_pending _ pending reset actor) life
    (by rw [state]; exact mana)
  refine ⟨⟨priority,?_,?_⟩,?_,?_,state⟩
  · simpa only [SharedBoardTypeFrames.Valid,seats] using before.typed
  · apply ActivatedDrawClock.window g r before.drawClock live turn
    · simp [ActivatedDrawClock.libraries,seats]
    · simp [point]
  · exact SharedCombatExtension.frame g r combat seats (by rw [state]; rfl) (by rw [state]; rfl)
  · intro first absent
    have eq := congrArg Game.first_damage_step state
    simp only at eq
    rw [eq,absent] at first
    simp at first

#print axioms begins
end SharedDamageEntry
