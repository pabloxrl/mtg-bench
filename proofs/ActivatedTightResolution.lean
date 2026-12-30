import ActivatedTightMenu

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTightResolution
open ActivatedDamageBound

@[step] theorem resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (selected : ActivatedRegistry.SelectedProgram program)
    (domain : ActivatedPost.Composition g spell program)
    (fresh : InteractionIdentity.Fresh g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (temporary : SpellTemporaryBounds.Bounded 18 g) (lands : LandsZero g) (plain : LegacyPlain.Plain g) :
    Game.resolve_spell g spell ⦃ r => LandsZero r ∧ ActivatedTightDamage.Tight r ⦄ := by
  rw [ActivatedResolution.dispatch g spell source program payload]
  apply WP.spec_mono (ActivatedPost.resolve g spell program source payload
    domain.targets domain.head domain.next domain.post)
  intro r h
  obtain ⟨after,failed,pruned,executed,cleaned,state⟩ := h
  have afterLands := selected_lands g after spell program _ _ failed selected executed fresh lands
  have afterTemp := ActivatedDomain.selected_temporary 18 g after spell program _ _ failed selected executed temporary
  have afterCards : ∀ i : Fin 2, ∀ p ∈ after.seats.val[i.val].board.val, p.card.val < 52 := by
    have objects := SpellObjects.executed g after spell program _ _ failed (ActivatedRegistry.no_allocation program selected) executed
    intro i p hp
    have mem := (objects i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩)
    obtain ⟨old,hold,key⟩ := List.mem_map.mp mem
    have same := congrArg Prod.snd key
    have hc := cards i old hold
    simp only [SpellObjects.key] at same
    omega
  have prunedLands := post_lands after pruned cleaned afterLands
  have afterPlain : LegacyPlain.Plain after :=
    ⟨SpellPhysical.preserved g after spell program _ _ failed (ActivatedRegistry.no_allocation program selected) plain.1 executed,
     SpellCounterBound.preserved 0 g after spell program _ _ failed (ActivatedRegistry.no_counters program selected) plain.2 executed⟩
  have prunedRoom := ActivatedTightDamage.post after pruned cleaned afterCards afterTemp afterLands afterPlain
  rw [state]
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨prunedLands,prunedRoom⟩

@[step] theorem popped (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (rest : alloc.vec.Vec StackSpell)
    (spell : StackSpell) (source : U8) (program : spells.Program)
    (stack : g.stack.val = rest.val ++ [spell]) (payload : spell.ability = some (source,program)) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => LandsZero r ∧ ActivatedTightDamage.Tight r ⦄ := by
  have core := domain.combat.turn.state.core
  have geometry := domain.combat.turn.state.geometry
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  obtain ⟨registered,ability,definition,effect⟩ := core.structural.payload spell member source program payload
  have selected := ActivatedRegistry.program_shape spell.card registered ability program definition effect
  obtain ⟨temporary,damageRoom,lands⟩ := ActivatedBoardFrames.components g core.bounds
  have boundary := ActivatedDomain.popped decks g core.structural.inventory core.structural.allocation core.structural.identities
    rest spell stack temporary (fun i p hp => by have h := core.plain.2 i p hp; omega) (by
      intro i p hp
      have cards := ActivatedAttack.board_cards decks g core.structural.inventory core.structural.legacy
      fin_cases i
      · exact cards .One p hp
      · exact cards .Two p hp) geometry.combat geometry.blockers
  have composition := ActivatedDomain.composition (InteractionStack.popped g rest) spell program boundary selected
    (ActivatedDamageBound.margin g damageRoom 1 (by decide))
  apply resolves (InteractionStack.popped g rest) spell program source payload selected composition
    ⟨core.structural.identities.below,core.structural.identities.unique⟩
  · intro i p hp
    have cards := ActivatedAttack.board_cards decks g core.structural.inventory core.structural.legacy
    fin_cases i
    · exact cards .One p hp
    · exact cards .Two p hp
  · exact ActivatedResource.bounded decks g core.structural.inventory core.resource
  · exact lands
  · exact core.plain

#print axioms popped
#print axioms resolves
end ActivatedTightResolution
