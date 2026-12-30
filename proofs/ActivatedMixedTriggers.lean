import ActivatedAbilityInvariant
import TriggerLegacyPrograms

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedMixedTriggers
open OpeningTransition ActivatedInventory

@[step] theorem ability (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (source : U8) (program : spells.Program)
    (payload : spell.ability = some (source,program))
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      r.triggers = g.triggers ⦄ := by
  have present : spell ∈ g.stack.val := by rw [stack]; simp
  obtain ⟨registered,ability,definition,effect⟩ := domain.structural.payload spell present source program payload
  have selected := ActivatedRegistry.program_shape spell.card registered ability program definition effect
  obtain ⟨temporary,damageRoom,lands⟩ := ActivatedBoardFrames.components g domain.bounds
  have boundary := ActivatedDomain.popped decks g domain.structural.inventory domain.structural.allocation domain.structural.identities
    rest spell stack temporary (fun i p hp => by have h := domain.plain.2 i p hp; omega) (by

      intro i p hp

      have card := ActivatedInventory.supported_legacy decks g domain.structural.inventory domain.structural.legacy

        (if i.val = 0 then Player.One else Player.Two) p.card

      apply card

      fin_cases i <;> simp [ActivatedInventory.inventory,InteractionInventory.seatCards,TwoDeck.atPlayer,TwoDeck.player]

      all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))) combat blockers
  have composition := ActivatedDomain.composition (InteractionStack.popped g rest) spell program boundary selected
    (ActivatedDamageBound.margin g damageRoom 1 (by decide))
  exact TriggerLegacyPrograms.ability_resolves (InteractionStack.popped g rest) spell source program payload composition

@[step] theorem ordinary (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (program : spells.Program) (definition : (Mana.facts spell.card).ability = .Spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      r.triggers = g.triggers ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
  have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack ordinary combat blockers
  have composition := SpellDomain.composition _ spell program registered definition boundary
  rw [SpellProgram.dispatch _ spell program ordinary registered definition]
  exact TriggerLegacyPrograms.ordinary_resolves (InteractionStack.popped g rest) spell program ordinary composition

@[step] theorem creature (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (damage : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      r.triggers = g.triggers ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
  have capacity := ActivatedOrdinaryBoundary.fresh_slot decks g spell domain.structural.inventory domain.structural.allocation member ordinary
  have total := ActivatedInventory.seat_total decks g domain.structural.inventory spell.controller
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
  apply WP.spec_mono (InteractionResolution.creature_resolves (InteractionStack.popped g rest) spell ordinary registered damage program
    (by simpa only [InteractionStack.popped] using
      (show (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max by omega))
    (by simpa only [InteractionStack.popped] using (show g.next_id.val < 255 by omega)))
  rintro r ⟨board,next,nextId,objects,state⟩
  rw [state]
  rfl

@[step] theorem damage (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (first second : U16) (definition : (Mana.facts spell.card).ability = .Damage first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      r.triggers = g.triggers ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
  have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack ordinary combat blockers
  obtain ⟨temporary,room,lands⟩ := ActivatedBoardFrames.components g domain.bounds
  have ready := ActivatedDamageDomain.ready _ spell boundary room _
    (ActivatedDamageDomain.damage_bound spell.card registered first second definition)
  apply WP.spec_mono (ActivatedDamageDomain.resolves decks g domain rest spell ordinary stack combat blockers first second definition)
  rintro r ⟨pruned,state,active,stacked,mana,priority,stable,after,effects,post⟩
  have frame := InteractionEffects.effects_frame (InteractionStack.popped g rest) after spell.targets first second effects
  obtain ⟨grave,r0,r1,_,_,_,pruning,_⟩ := post
  have preserved : pruned.triggers = g.triggers := by
    rw [pruning]
    change after.triggers = g.triggers
    have same := congrArg Game.triggers frame.1
    exact same
  rw [state]
  unfold InteractionDamageResolution.finish
  split_ifs <;> exact preserved

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      r.triggers = g.triggers ⦄ := by
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨source,program⟩ := captured
    exact ActivatedMixedTriggers.ability decks g domain rest spell source program payload stack combat blockers
  | none =>
    by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
    · obtain ⟨first,second,definition⟩ := damage
      exact ActivatedMixedTriggers.damage decks g domain rest spell payload stack combat blockers first second definition
    · by_cases program : ∃ p, (Mana.facts spell.card).ability = .Spell p
      · obtain ⟨p,definition⟩ := program
        exact ActivatedMixedTriggers.ordinary decks g domain rest spell payload stack combat blockers p definition
      · exact ActivatedMixedTriggers.creature decks g domain rest spell payload stack
          (fun first second definition => damage ⟨first,second,definition⟩)
          (fun p definition => program ⟨p,definition⟩)

#print axioms resolves
#print axioms ability
#print axioms ordinary
#print axioms creature
#print axioms damage
end ActivatedMixedTriggers
