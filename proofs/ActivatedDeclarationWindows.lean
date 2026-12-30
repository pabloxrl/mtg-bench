import ActivatedLiveDeclarations
import ActivatedWindowFrames

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDeclarationWindows

def opened (g : Game) (point : PriorityPoint) : Game :=
  {g with actor := g.active, priority_point := some point, priority := ⟨g.active,g.active,false⟩}

theorem preserves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (live : g.outcome = none)
    (point : g.priority_point = none) (next : PriorityPoint)
    (window : next = .AfterAttackers ∨ next = .AfterBlockers)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    ActivatedLiveDomain.Domain decks (opened g next) := by
  have state := ActivatedWindowFrames.reset decks g (opened g next) domain.combat.turn.state empty
    rfl rfl rfl rfl ⟨rfl,fun _ => rfl⟩
    ⟨domain.combat.turn.state.geometry.combat,domain.combat.turn.state.geometry.blockers⟩ mana
  refine ⟨⟨⟨state,?_⟩,ActivatedCombatPost.same g _ domain.combat.combat rfl rfl rfl⟩,?_⟩
  · apply ActivatedDrawClock.window g (opened g next) domain.combat.turn.clock live rfl (le_refl _)
    simp [point]
  · intro _ player
    have bound := domain.life live player
    rcases window with rfl | rfl <;>
      simpa only [AdvancedClock.WindowValid,AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedResolve.seatAt,opened,point] using bound

@[step] theorem attacks (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = none)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧ ActivatedLiveDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.finish_attacks g (ActivatedAttack.attack_domain decks g domain.combat.turn live phase point))
  rintro r ⟨ok,state⟩
  rw [state]
  exact ⟨ok,preserves decks g domain live point .AfterAttackers (Or.inl rfl) empty mana⟩

@[step] theorem blocks (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ ActivatedLiveDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (CombatAPI.finish_blocks g (ActivatedBlock.block_domain decks g domain.combat.turn domain.combat.combat live phase point))
  rintro r ⟨ok,state⟩
  rw [state]
  exact ⟨ok,preserves decks g domain live point .AfterBlockers (Or.inr rfl) empty mana⟩

/-- Initialized library depletion bounds the turn, which bounds live lifelink
    arithmetic without requiring an independent numeric life hypothesis. -/
theorem life_bound (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (live : g.outcome = none) :
    ∀ p, (AdvancedResolve.seatAt g p).life.val ≤ 40000 := by
  have turn := ActivatedDrawClock.turn_bound g domain.combat.turn.clock live
  exact InteractionCombatClock.bounded g (domain.life live) (by omega)

#print axioms life_bound
#print axioms preserves
#print axioms attacks
#print axioms blocks
end ActivatedDeclarationWindows
