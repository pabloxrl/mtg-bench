import ActivatedAnnounceEffect

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResolveEffect

/-- Captured ability programs resolve independently of their former source.
    Only physical spells enter a graveyard; all paths retain ordered effects,
    target revalidation, simultaneous lethal cleanup and combat pruning. -/
def Effect (g : Game) (spell : StackSpell) (r : Game) : Prop :=
  match spell.ability with
  | some (_,program) => ∃ (after pruned : Game) (failed : Bool),
      SpellProgram.Executed g after spell program
        (SpellTargets.slotLegal g program spell.targets .First)
        (SpellTargets.slotLegal g program spell.targets .Second) failed ∧
      ActivatedPost.Post after pruned ∧ r = SpellProgram.finish pruned spell.controller failed
  | none =>
    ((∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second) ∧
      (∀ program, (Mana.facts spell.card).ability ≠ .Spell program) ∧
      InteractionResolver.CreatureResult g spell r) ∨
    (∃ (first second : U16) (after pruned : Game),
      (Mana.facts spell.card).ability = .Damage first second ∧
      InteractionEffects.Effects g spell.targets first second after ∧
      InteractionResolutionState.Post after spell pruned ∧ r = InteractionDamageResolution.finish pruned) ∨
    ∃ (program : spells.Program) (after pruned : Game) (failed : Bool),
      (Mana.facts spell.card).ability = .Spell program ∧
      SpellProgram.Executed g after spell program
        (SpellTargets.slotLegal g program spell.targets .First)
        (SpellTargets.slotLegal g program spell.targets .Second) failed ∧
      SpellPost.Post after spell pruned ∧ r = SpellProgram.finish pruned spell.controller failed

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (geometry : ActivatedGeometry.Bounded g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell]) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Effect (InteractionStack.popped g rest) spell r ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨source,program⟩ := captured
    obtain ⟨registered,ability,definition,effect⟩ := domain.structural.payload spell member source program payload
    have selected := ActivatedRegistry.program_shape spell.card registered ability program definition effect
    obtain ⟨temporary,damageRoom,lands⟩ := ActivatedBoardFrames.components g domain.bounds
    have boundary := ActivatedDomain.popped decks g domain.structural.inventory domain.structural.allocation domain.structural.identities
      rest spell stack temporary (fun i p hp => by have h := domain.plain.2 i p hp; omega) (by

        intro i p hp

        have card := ActivatedInventory.supported_legacy decks g domain.structural.inventory domain.structural.legacy

          (if i.val = 0 then Player.One else Player.Two) p.card

        apply card

        fin_cases i <;> simp [ActivatedInventory.inventory,InteractionInventory.seatCards,TwoDeck.atPlayer,TwoDeck.player]

        all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))) geometry.combat geometry.blockers
    have composition := ActivatedDomain.composition (InteractionStack.popped g rest) spell program boundary selected
      (ActivatedDamageBound.margin g damageRoom 1 (by decide))
    rw [ActivatedResolution.dispatch _ spell source program payload]
    apply WP.spec_mono (ActivatedPost.resolve _ spell program source payload composition.targets composition.head composition.next composition.post)
    rintro r ⟨after,failed,pruned,execution,cleaned,state⟩
    simp only [Effect,payload]
    exact ⟨after,pruned,failed,execution,cleaned,state⟩
  | none =>
    have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member payload domain.structural.legacy
    simp only [Effect,payload]
    by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
    · obtain ⟨first,second,definition⟩ := damage
      apply WP.spec_mono (ActivatedDamageDomain.resolves decks g domain rest spell payload stack geometry.combat geometry.blockers first second definition)
      rintro r ⟨pruned,state,_,_,_,_,_,after,effects,post⟩
      exact Or.inr (Or.inl ⟨first,second,after,pruned,definition,effects,post,state⟩)
    · by_cases program : ∃ p, (Mana.facts spell.card).ability = .Spell p
      · obtain ⟨p,definition⟩ := program
        have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack payload geometry.combat geometry.blockers
        have composition := SpellDomain.composition _ spell p registered definition boundary
        rw [SpellProgram.dispatch _ spell p payload registered definition]
        apply WP.spec_mono (SpellPost.resolve _ spell p payload composition.targets composition.head composition.next composition.post)
        rintro r ⟨after,failed,pruned,execution,cleaned,state⟩
        exact Or.inr (Or.inr ⟨p,after,pruned,failed,definition,execution,cleaned,state⟩)
      · have capacity := ActivatedOrdinaryBoundary.fresh_slot decks g spell domain.structural.inventory domain.structural.allocation member payload
        have total := ActivatedInventory.seat_total decks g domain.structural.inventory spell.controller
        have big : 40 < Usize.max := by
          rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
        apply WP.spec_mono (InteractionResolution.creature_resolves (InteractionStack.popped g rest) spell payload registered
          (fun first second definition => damage ⟨first,second,definition⟩)
          (fun p definition => program ⟨p,definition⟩)
          (by simpa only [InteractionStack.popped] using
            (show (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max by omega))
          (by simpa only [InteractionStack.popped] using (show g.next_id.val < 255 by omega)))
        intro r result
        exact Or.inl ⟨fun first second definition => damage ⟨first,second,definition⟩,
          fun p definition => program ⟨p,definition⟩,result⟩

#print axioms resolves
end ActivatedResolveEffect
