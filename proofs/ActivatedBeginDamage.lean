import ActivatedDeclarationWindows
import AdvancedBegin

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedBeginDamage

@[step] theorem snapshot (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) :
    Game.begin_damage g ⦃ r =>
      r.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly g) ∧
      r = {g with early_participants := r.early_participants, first_damage_step := !r.early_participants.val.isEmpty} ⦄ := by
  apply AdvancedBegin.begin_damage g domain.combat.turn.state.geometry.combat
  · exact ActivatedAttack.board_bound decks g domain.combat.turn.state.core.structural.inventory
  · exact InteractionIdentity.board_unique g domain.combat.turn.state.core.structural.identities
  · exact ActivatedAttack.board_cards decks g domain.combat.turn.state.core.structural.inventory domain.combat.turn.state.core.structural.legacy
  · exact domain.combat.turn.state.geometry.blockers

/-- Capturing first/double-strike participants does not change physical zones,
    resource budgets, draw depletion or persistent combat membership. -/
theorem frame (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedCombatDomain.Domain decks g) (early : alloc.vec.Vec U8) (first : Bool) :
    ActivatedCombatDomain.Domain decks {g with early_participants := early, first_damage_step := first} := by
  rcases domain with ⟨⟨⟨⟨structural,bounds,potential,resource,plain⟩,geometry⟩,clock⟩,combat⟩
  rcases structural with ⟨inventory,identities,allocation,payload,protocol,triggers_empty,legacy⟩
  exact ⟨⟨⟨⟨⟨inventory,⟨identities.below,identities.unique⟩,allocation,payload,⟨protocol.active,protocol.owner⟩,triggers_empty,legacy⟩,bounds,potential,⟨resource.nonnegative,resource.power,resource.toughness⟩,plain⟩,⟨geometry.combat,geometry.blockers⟩⟩,clock⟩,⟨combat.attackers,combat.attackerRefs,combat.blockers,combat.blockerRefs,combat.lengths,combat.history⟩⟩

@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) :
    Game.begin_damage g ⦃ r => ActivatedCombatDomain.Domain decks r ∧
      (r.first_damage_step = true → r.early_participants.val ≠ []) ⦄ := by
  apply WP.spec_mono (snapshot decks g domain)
  rintro r ⟨participants,state⟩
  constructor
  · rw [state]
    exact frame decks g domain.combat _ _
  · intro first empty
    have eq := congrArg Game.first_damage_step state
    simp only at eq
    rw [eq,empty] at first
    simp at first

#print axioms snapshot
#print axioms frame
#print axioms preserves
end ActivatedBeginDamage
