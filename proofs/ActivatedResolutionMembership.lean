import ActivatedCombatPost
import ActivatedMixedStack

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResolutionMembership

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (geometry : ActivatedGeometry.Bounded g)
    (combat : ActivatedCombatMembership.Valid g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell]) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedCombatMembership.Valid r ⦄ := by
  have beforeValid := ActivatedCombatPost.same g (InteractionStack.popped g rest) combat rfl rfl rfl
  have fresh : InteractionIdentity.Fresh (InteractionStack.popped g rest) :=
    ⟨domain.structural.identities.below,domain.structural.identities.unique⟩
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
    have frame := (SpellConservation.executed (InteractionStack.popped g rest) after spell program _ _ failed execution).1
    have objects := SpellObjects.executed (InteractionStack.popped g rest) after spell program _ _ failed (ActivatedRegistry.no_allocation program selected) execution
    have preserved := ActivatedCombatPost.ability (InteractionStack.popped g rest) after pruned beforeValid fresh objects frame cleaned
    rw [state]
    exact ActivatedCombatPost.finish pruned spell.controller failed preserved
  | none =>
    have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member payload domain.structural.legacy
    by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
    · obtain ⟨first,second,definition⟩ := damage
      have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack payload geometry.combat geometry.blockers
      obtain ⟨temporary,room,lands⟩ := ActivatedBoardFrames.components g domain.bounds
      have ready := ActivatedDamageDomain.ready _ spell boundary room _
        (ActivatedDamageDomain.damage_bound spell.card registered first second definition)
      apply WP.spec_mono (ActivatedDamageDomain.resolves decks g domain rest spell payload stack geometry.combat geometry.blockers first second definition)
      rintro r ⟨pruned,state,_,_,_,_,_,after,effects,post⟩
      have afterState := ActivatedDamageEffects.effects (InteractionStack.popped g rest) after spell.targets first second ready
        ⟨fresh,⟨domain.resource.nonnegative,domain.resource.power,domain.resource.toughness⟩,temporary,lands,domain.plain⟩ effects
      have frame := (InteractionEffects.effects_frame (InteractionStack.popped g rest) after spell.targets first second effects).1
      have cards : ∀ i : Fin 2, ∀ p ∈ after.seats.val[i.val].board.val, p.card.val < 52 := by
        intro i p hp
        obtain ⟨old,hold,key⟩ := List.mem_map.mp ((afterState.2.objects i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
        have same := congrArg Prod.snd key
        have registered := boundary.cards i old hold
        simp only [SpellObjects.key] at same
        omega
      have cleaned := ActivatedDamageBridge.post after pruned spell post cards
      have preserved := ActivatedCombatPost.ordinary (InteractionStack.popped g rest) after pruned spell beforeValid fresh afterState.2.objects (by unfold SpellConservation.Frame; rw [frame]) cleaned
      rw [state]
      simp only [InteractionDamageResolution.finish]
      split_ifs <;> exact ActivatedCombatPost.same pruned _ preserved rfl rfl rfl
    · by_cases program : ∃ p, (Mana.facts spell.card).ability = .Spell p
      · obtain ⟨p,definition⟩ := program
        have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack payload geometry.combat geometry.blockers
        have composition := SpellDomain.composition _ spell p registered definition boundary
        rw [SpellProgram.dispatch _ spell p payload registered definition]
        apply WP.spec_mono (SpellPost.resolve _ spell p payload composition.targets composition.head composition.next composition.post)
        rintro r ⟨after,failed,pruned,execution,cleaned,state⟩
        have frame := (SpellConservation.executed (InteractionStack.popped g rest) after spell p _ _ failed execution).1
        have objects := SpellObjects.executed (InteractionStack.popped g rest) after spell p _ _ failed (SpellNoAllocation.ordinary spell.card registered p definition) execution
        have preserved := ActivatedCombatPost.ordinary (InteractionStack.popped g rest) after pruned spell beforeValid fresh objects frame cleaned
        rw [state]
        exact ActivatedCombatPost.finish pruned spell.controller failed preserved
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
        rintro r ⟨board,next,_,objects,state⟩
        rw [state]
        apply ActivatedCombatMembership.extended (InteractionStack.popped g rest) _ beforeValid
        refine ⟨rfl,rfl,rfl,?_,rfl,?_,?_,rfl,rfl,rfl⟩
        · intro i
          fin_cases i <;> cases controller : spell.controller <;>
            simp [InteractionStack.popped,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]
        · intro i
          fin_cases i <;> cases controller : spell.controller <;>
            simp [InteractionStack.popped,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller,objects,List.map_append]
          all_goals exact List.sublist_append_left _ _
        · intro i
          fin_cases i <;> cases controller : spell.controller <;>
            simp [InteractionStack.popped,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]

#print axioms resolves
end ActivatedResolutionMembership
