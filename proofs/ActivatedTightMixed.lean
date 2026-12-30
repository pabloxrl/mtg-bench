import ActivatedTightDamageSpell

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTightMixed
open ActivatedTightPriority

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell]) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedTightDamage.Tight r ⦄ := by
  have core := domain.live.combat.turn.state.core
  have geometry := domain.live.combat.turn.state.geometry
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨source,program⟩ := captured
    apply WP.spec_mono (ActivatedTightResolution.popped decks g domain.live rest spell source program stack payload)
    exact fun _ h => h.2
  | none =>
    have registered := ActivatedOrdinaryBoundary.registered decks g spell core.structural.inventory member payload core.structural.legacy
    by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
    · obtain ⟨first,second,definition⟩ := damage
      exact ActivatedTightDamageSpell.resolves decks g domain.live rest spell payload stack first second definition
    · by_cases program : ∃ p, (Mana.facts spell.card).ability = .Spell p
      · obtain ⟨p,definition⟩ := program
        have boundary := ActivatedOrdinaryBoundary.popped decks g core rest spell stack payload geometry.combat geometry.blockers
        have composition := SpellDomain.composition _ spell p registered definition boundary
        have bounds : ActivatedTightProgram.Bounded (InteractionStack.popped g rest) := by
          intro i p hp
          exact ⟨domain.tight i p hp,fun land => (core.bounds i p hp).2.2
            (by simp [SpellTargets.permanentLand,core.plain.1 i p hp,land])⟩
        apply WP.spec_mono (ActivatedTightProgram.resolves _ spell p payload registered definition composition bounds)
        exact fun r h i p hp => (h i p hp).1
      · have capacity := ActivatedOrdinaryBoundary.fresh_slot decks g spell core.structural.inventory core.structural.allocation member payload
        have total := ActivatedInventory.seat_total decks g core.structural.inventory spell.controller
        have big : 40 < Usize.max := by
          rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
        apply WP.spec_mono (InteractionResolution.creature_resolves (InteractionStack.popped g rest) spell payload registered
          (fun first second definition => damage ⟨first,second,definition⟩)
          (fun p definition => program ⟨p,definition⟩)
          (by simpa only [InteractionStack.popped] using
            (show (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max by omega))
          (by simpa only [InteractionStack.popped] using (show g.next_id.val < 255 by omega)))
        rintro r ⟨board,next,_,objects,state⟩
        have old : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val, p.damage.val ≤ 24 := by
          cases controller : spell.controller
          · exact domain.tight 0
          · exact domain.tight 1
        have added : ∀ p ∈ board.val, p.damage.val ≤ 24 := by
          intro p hp
          rw [objects] at hp
          rcases List.mem_append.mp hp with previous | new
          · exact old p previous
          · have eq := List.mem_singleton.mp new
            rw [eq]
            simp
        rw [state]
        intro i
        fin_cases i <;> cases controller : spell.controller <;>
          simp [InteractionStack.popped,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]
        all_goals first | exact added | exact domain.tight 0 | exact domain.tight 1

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have core := domain.live.combat.turn.state.core
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority)
  have tight : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedTightDamage.Tight r.2 ⦄ := by
    exact InteractionPass.resolves_actor_stable g actions ActivatedTightDamage.Tight live actual
      (by simpa only [order] using member) (core.structural.protocol.owner priority) passed nonempty
      (fun rest spell stack => resolves decks g domain rest spell stack.symm) (fun _ _ valid => valid)
  apply WP.spec_mono (WP.spec_and
    (ActivatedLiveDomain.passes decks g domain.live live priority member passed nonempty) tight)
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

#print axioms resolves
#print axioms passes
end ActivatedTightMixed
