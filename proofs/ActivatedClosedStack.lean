import ActivatedResolutionInvariant
import ActivatedDomain
import SpellLegalMenu
import TriggerLegacyPrograms

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedClosedStack
open InteractionActivation

def closed (g : Game) : Game := {g with actor := g.active}

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedComposition.Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (topAbility : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val → ∃ source program, spell.ability = some (source,program))
    (temporary : SpellTemporaryBounds.Bounded 320 g)
    (physical : SpellPhysical.Physical g) (counterBound : SpellCounterBound.Bounded 320 g)
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (damageRoom : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.damage.val + 1 ≤ 65535) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedComposition.Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.inventory domain.identities domain.legacy domain.triggers_empty live priority)
  have empty := TriggerMenu.ordinary_empty g actions .Pass live actual
    (by simpa only [order] using member) (by simp [TriggerMenu.PlacementChoice])
  have resolver : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedComposition.Domain decks (closed r) ∧ r.triggers.pending.val = [] ⦄ := by
    intro rest spell stack
    obtain ⟨source,program,payload⟩ := topAbility rest spell stack
    have present : spell ∈ g.stack.val := by rw [← stack]; simp
    obtain ⟨registered,ability,definition,effect⟩ := domain.payload spell present source program payload
    have selected := ActivatedRegistry.program_shape spell.card registered ability program definition effect
    have boundary := ActivatedDomain.popped decks g domain.inventory domain.allocation domain.identities
      rest spell stack.symm temporary counterBound (by
        intro i p hp
        have card := ActivatedInventory.supported_legacy decks g domain.inventory domain.legacy
          (if i.val = 0 then Player.One else Player.Two) p.card
        apply card
        fin_cases i <;> simp [ActivatedInventory.inventory,InteractionInventory.seatCards,TwoDeck.atPlayer,TwoDeck.player]
        all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))) combat blockers
    have composition := ActivatedDomain.composition (InteractionStack.popped g rest) spell program boundary selected damageRoom
    have remaining : ActivatedPayload.Supported rest.val := by
      apply ActivatedPayload.popped rest.val spell
      rw [stack]; exact domain.payload
    apply WP.spec_mono (WP.spec_and (ActivatedResolutionInvariant.resolves decks (InteractionStack.popped g rest)
      (ActivatedConservation.popped decks g rest spell source program payload stack.symm domain.inventory)
      ⟨domain.identities.below,domain.identities.unique⟩ domain.allocation remaining spell source program payload physical (ActivatedRegistry.no_allocation program selected) composition)
      (TriggerLegacyPrograms.ability_resolves (InteractionStack.popped g rest) spell source program payload composition))
    rintro r ⟨h,triggers⟩
    refine ⟨?_,?_⟩
    swap
    · rw [triggers]; exact empty
    refine ⟨h.1,⟨h.2.1.below,h.2.1.unique⟩,h.2.2.1,h.2.2.2.1,⟨?_,?_⟩,?_,domain.legacy⟩
    · change r.priority.active = r.active
      rw [h.2.2.2.2.1,h.2.2.2.2.2]
      exact domain.protocol.active
    · intro _
      change r.priority.holder = r.active
      rw [h.2.2.2.2.1,h.2.2.2.2.2]
      exact domain.protocol.active
    · change r.triggers.pending.val = []
      rw [triggers]
      exact domain.triggers_empty
  apply WP.spec_mono (InteractionPass.resolves g actions (fun r => ActivatedComposition.Domain decks (closed r) ∧ r.triggers.pending.val = [])
    live actual (by simpa only [order] using member) (domain.protocol.owner priority) passed nonempty resolver (fun _ h => h.2))
  intro r h
  obtain ⟨ok,resolved,valid,state⟩ := h
  rw [state]
  exact ⟨ok,valid.1⟩

#print axioms resolves
end ActivatedClosedStack
