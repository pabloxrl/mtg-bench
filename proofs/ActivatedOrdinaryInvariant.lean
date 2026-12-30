import LegacyPlainOrdinary
import ActivatedOrdinaryPotential
import ActivatedOrdinaryBoard
import TriggerLegacyPrograms

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedOrdinaryInvariant
open ActivatedClosedStack

/-- The selected ordinary program may resolve among ability snapshots without
    losing any initialized physical or arithmetic invariant. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (program : spells.Program) (definition : (Mana.facts spell.card).ability = .Spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      ActivatedInvariant.Domain decks (closed r) ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
  have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack ordinary combat blockers
  have composition := SpellDomain.composition _ spell program registered definition boundary
  have poppedBudget : ActivatedPotential.Budget (InteractionStack.popped g rest) := by
    have stackLength := congrArg List.length stack
    simp only [List.length_append,List.length_cons,List.length_nil] at stackLength
    have budget := domain.potential
    simp only [ActivatedPotential.Budget,ActivatedPotential.potential,InteractionStack.popped,alloc.vec.Vec.length] at budget ⊢
    omega
  have raw : ActivatedOrdinaryBoard.Bounded (InteractionStack.popped g rest) := by
    intro i p hp
    have bound := domain.bounds i p hp
    exact bound.2
  have triggerFrame := TriggerLegacyPrograms.ordinary_resolves (InteractionStack.popped g rest) spell program ordinary composition
  rw [← SpellProgram.dispatch _ spell program ordinary registered definition] at triggerFrame
  have plain := LegacyPlainOrdinary.resolves (InteractionStack.popped g rest) spell program ordinary registered definition composition domain.plain
  apply WP.spec_mono (WP.spec_and plain (WP.spec_and triggerFrame (WP.spec_and
    (ActivatedOrdinaryStructure.resolves decks g domain rest spell ordinary stack combat blockers program definition)
    (WP.spec_and (ActivatedOrdinaryResources.program decks g domain domain.resource rest spell ordinary stack combat blockers program definition)
      (WP.spec_and (ActivatedOrdinaryPotential.resolves _ spell program ordinary registered definition composition poppedBudget)
        (ActivatedOrdinaryBoard.resolves _ spell program ordinary registered definition composition raw))))))
  rintro r ⟨plain,triggerFrame,h⟩
  obtain ⟨inventory,identities,allocation,payload,priority,active⟩ := h.1
  have resource := h.2.1.2
  have temp := ActivatedResource.bounded decks r inventory resource
  refine ⟨⟨inventory,⟨identities.below,identities.unique⟩,allocation,payload,⟨?_,?_⟩,?_,domain.structural.legacy⟩,?_,h.2.2.1,
    ⟨resource.nonnegative,resource.power,resource.toughness⟩,plain⟩
  · change r.priority.active = r.active
    rw [priority,active]
    exact domain.structural.protocol.active
  · intro _
    change r.priority.holder = r.active
    rw [priority,active]
    exact domain.structural.protocol.active
  · change r.triggers.pending.val = []
    rw [triggerFrame]
    exact domain.structural.triggers_empty
  · intro i p hp
    have stats := temp i p hp
    have raw := h.2.2.2 i p hp
    refine ⟨?_,raw⟩
    simp only [SpellTemporaryBounds.Stats] at stats ⊢
    omega

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (topProgram : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val → spell.ability = none ∧
        ∃ program, (Mana.facts spell.card).ability = .Spell program)
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  have empty := TriggerMenu.ordinary_empty g actions .Pass live actual
    (by simpa only [order] using member) (by simp [TriggerMenu.PlacementChoice])
  have resolver : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedInvariant.Domain decks (closed r) ∧ r.triggers.pending.val = [] ⦄ := by
    intro rest spell stack
    obtain ⟨ordinary,program,definition⟩ := topProgram rest spell stack
    have member : spell ∈ g.stack.val := by rw [← stack]; simp
    have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
    have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack.symm ordinary combat blockers
    have composition := SpellDomain.composition _ spell program registered definition boundary
    have frame := TriggerLegacyPrograms.ordinary_resolves (InteractionStack.popped g rest) spell program ordinary composition
    rw [← SpellProgram.dispatch _ spell program ordinary registered definition] at frame
    apply WP.spec_mono (WP.spec_and (resolves decks g domain rest spell ordinary stack.symm combat blockers program definition) frame)
    rintro r ⟨valid,preserved⟩
    exact ⟨valid,by rw [preserved]; exact empty⟩
  apply WP.spec_mono (InteractionPass.resolves g actions (fun r => ActivatedInvariant.Domain decks (closed r) ∧ r.triggers.pending.val = [])
    live actual (by simpa only [order] using member) (domain.structural.protocol.owner priority) passed nonempty resolver (fun _ h => h.2))
  rintro r ⟨ok,resolved,valid,state⟩
  rw [state]
  exact ⟨ok,valid.1⟩

#print axioms resolves
#print axioms passes
end ActivatedOrdinaryInvariant
