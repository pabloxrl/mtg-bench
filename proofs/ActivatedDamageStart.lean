import ActivatedDeclarationClosure

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageStart

@[step] theorem begins (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.begin_damage (ActivatedDamageEntry.entering g) ⦃ r =>
      ActivatedResponseDomain.Domain decks r ∧ r.outcome = none ∧ r.phase = .Damage ∧
      r.priority_point = none ∧ (r.first_damage_step = true → r.early_participants.val ≠ []) ⦄ := by
  have actual := AdvancedBegin.begin_damage (ActivatedDamageEntry.entering g)
    domain.state.live.combat.turn.state.geometry.combat
    (ActivatedAttack.board_bound decks g domain.state.live.combat.turn.state.core.structural.inventory)
    (InteractionIdentity.board_unique g domain.state.live.combat.turn.state.core.structural.identities)
    (ActivatedAttack.board_cards decks g domain.state.live.combat.turn.state.core.structural.inventory domain.state.live.combat.turn.state.core.structural.legacy)
    domain.state.live.combat.turn.state.geometry.blockers
  apply WP.spec_mono (WP.spec_and
    (ActivatedDamageEntry.begins decks g domain.state.live live phase point empty mana) actual)
  rintro r ⟨⟨valid,snapshot⟩,_,state⟩
  refine ⟨⟨⟨valid,?_⟩,?_⟩,?_,?_,?_,snapshot⟩
  · rw [state]; exact domain.state.tight
  · rw [state]; exact domain.zero
  · rw [state]; exact live
  · rw [state]; rfl
  · rw [state]; rfl

@[step] theorem advances (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    (do let started ← Game.begin_damage (ActivatedDamageEntry.entering g)
        Game.advance_damage started) ⦃ r => ActivatedDamageClosure.Continuing decks r ⦄ := by
  step with begins decks g domain live phase point empty mana as ⟨started,valid,alive,damage,noPoint,snapshot⟩
  exact ActivatedDamageClosure.advance decks started valid.state alive
    (ActivatedAllocations.bounds started valid.zero) damage noPoint snapshot

#print axioms begins
#print axioms advances
end ActivatedDamageStart
