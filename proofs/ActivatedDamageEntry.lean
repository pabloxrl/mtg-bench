import ActivatedBeginDamage

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageEntry

def entering (g : Game) : Game := {g with phase := .Damage, priority_point := none}

@[step] theorem begins (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.begin_damage (entering g) ⦃ r => ActivatedLiveDomain.Domain decks r ∧
      (r.first_damage_step = true → r.early_participants.val ≠ []) ⦄ := by
  have actual := AdvancedBegin.begin_damage (entering g) domain.combat.turn.state.geometry.combat
    (ActivatedAttack.board_bound decks g domain.combat.turn.state.core.structural.inventory)
    (InteractionIdentity.board_unique g domain.combat.turn.state.core.structural.identities)
    (ActivatedAttack.board_cards decks g domain.combat.turn.state.core.structural.inventory domain.combat.turn.state.core.structural.legacy)
    domain.combat.turn.state.geometry.blockers
  apply WP.spec_mono actual
  rintro r ⟨participants,state⟩
  have seats : r.seats = g.seats := by rw [state]; rfl
  have turn : r.turn = g.turn := by rw [state]; rfl
  have phaseR : r.phase = .Damage := by rw [state]; rfl
  have pointR : r.priority_point = none := by rw [state]; rfl
  have protocol : InteractionInvariant.Protocol r := by
    constructor
    · rw [state]
      exact domain.combat.turn.state.core.structural.protocol.active
    · intro priority
      simp [InteractionInvariant.HasPriority,pointR,phaseR] at priority
  have geometry : ActivatedGeometry.Bounded r := by
    rw [state]
    exact ⟨domain.combat.turn.state.geometry.combat,domain.combat.turn.state.geometry.blockers⟩
  have core := ActivatedWindowFrames.reset decks g r domain.combat.turn.state empty seats
    (by rw [state]; rfl) (by rw [state]; rfl) (by rw [state]; rfl) protocol geometry
    (by rw [state]; exact mana)
  have clock : ActivatedDrawClock.Bounded r := by
    apply ActivatedDrawClock.window g r domain.combat.turn.clock live turn
    · simp only [ActivatedDrawClock.libraries,seats]; exact le_refl _
    · simp [point]
  have combat := ActivatedCombatPost.same g r domain.combat.combat seats
    (by rw [state]; rfl) (by rw [state]; rfl)
  have life : ActivatedLifeClock.Bounded r := by
    intro _ player
    have bound := domain.life live player
    simp only [AdvancedClock.windowCeiling,point,AdvancedClock.ceiling,phase,AdvancedClock.allowance] at bound
    change (AdvancedResolve.seatAt r player).life.val ≤ AdvancedClock.windowCeiling r
    simp only [AdvancedClock.windowCeiling,pointR,AdvancedClock.ceiling,turn,AdvancedResolve.seatAt,seats]
    change (AdvancedResolve.seatAt g player).life.val ≤ _
    omega
  refine ⟨⟨⟨⟨core,clock⟩,combat⟩,life⟩,?_⟩
  intro first absent
  have eq := congrArg Game.first_damage_step state
  simp only at eq
  rw [eq,absent] at first
  simp at first

#print axioms begins
end ActivatedDamageEntry
