import ActivatedDamagePost

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageInvariant
open ActivatedInventory

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (first second : U16) (definition : (Mana.facts spell.card).ability = .Damage first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      ActivatedInvariant.Domain decks (ActivatedClosedStack.closed r) ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
  have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack ordinary combat blockers
  obtain ⟨temporary,room,lands⟩ := ActivatedBoardFrames.components g domain.bounds
  have ready := ActivatedDamageDomain.ready _ spell boundary room _
    (ActivatedDamageDomain.damage_bound spell.card registered first second definition)
  apply WP.spec_mono (ActivatedDamageDomain.resolves decks g domain rest spell ordinary stack combat blockers first second definition)
  rintro r ⟨pruned,state,active,stacked,mana,priority,stable,after,effects,post⟩
  have afterState := ActivatedDamageEffects.effects (InteractionStack.popped g rest) after spell.targets first second ready
    ⟨⟨domain.structural.identities.below,domain.structural.identities.unique⟩,
      ⟨domain.resource.nonnegative,domain.resource.power,domain.resource.toughness⟩,temporary,lands,domain.plain⟩ effects
  have afterFrame := InteractionEffects.effects_frame (InteractionStack.popped g rest) after spell.targets first second effects
  have afterCards : ∀ i : Fin 2, ∀ p ∈ after.seats.val[i.val].board.val, p.card.val < 52 := by
    intro i p hp
    have mem := (afterState.2.objects i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩)
    obtain ⟨old,hold,key⟩ := List.mem_map.mp mem
    have same := congrArg Prod.snd key
    have registered := boundary.cards i old hold
    simp only [SpellObjects.key] at same
    omega
  have cleaned := ActivatedDamageBridge.post after pruned spell post afterCards
  have inventory : Conserved decks pruned := by
    intro player
    have perm := (ActivatedSpellConservation.post after pruned spell afterState.1.plain.1 cleaned player).trans
      ((afterState.2.inventory player).append_right _)
    have popped : ActivatedInventory.inventory (InteractionStack.popped g rest) player ++
        (if spell.controller = player then [spell.card] else []) = ActivatedInventory.inventory g player := by
      by_cases same : spell.controller = player <;>
        simp [ActivatedInventory.inventory,stackCards,InteractionStack.popped,stack,List.filter_append,List.map_append,List.append_assoc,same,ordinary]
    rw [popped] at perm
    exact perm.trans (domain.structural.inventory player)
  have postFrame := SpellAllocation.post after pruned spell cleaned
  have nextId : pruned.next_id = g.next_id := by
    rw [postFrame.2.1,afterFrame.1]
    rfl
  have remaining : SpellAllocation.Retained (InteractionStack.popped g rest) pruned :=
    fun i => (postFrame.1 i).trans (afterState.2.remaining i)
  have allocation := ActivatedOrdinaryStructure.allocation decks g pruned domain.structural.inventory inventory
    domain.structural.allocation rest spell ordinary stack ⟨remaining,nextId,stacked⟩
  have postObjects := SpellObjects.post after pruned spell cleaned
  have objects : (SpellObjects.keys pruned).Sublist (SpellObjects.keys (InteractionStack.popped g rest)) :=
    ((postObjects 0).trans (afterState.2.objects 0)).append ((postObjects 1).trans (afterState.2.objects 1))
  have fresh := ActivatedResolutionInvariant.identities (InteractionStack.popped g rest) pruned
    ⟨domain.structural.identities.below,domain.structural.identities.unique⟩ nextId objects
  have bounds := ActivatedDamagePost.bounds after pruned spell cleaned afterCards afterState.1.temporary afterState.1.lands afterState.1.plain.2
  have resource := ActivatedResourceResolution.growth after pruned
    (SpellResourcePost.post after pruned spell cleaned afterState.1.resource.nonnegative) afterState.1.resource
  have credits : ActivatedPotentialResolution.Credits (InteractionStack.popped g rest) pruned := by
    have postCredits := ActivatedOrdinaryPotential.post after pruned spell cleaned
    exact fun i => le_trans (postCredits i) (afterState.2.credits i)
  have poppedBudget : ActivatedPotential.Budget (InteractionStack.popped g rest) := by
    have stackLength := congrArg List.length stack
    simp only [List.length_append,List.length_cons,List.length_nil] at stackLength
    have budget := domain.potential
    simp only [ActivatedPotential.Budget,ActivatedPotential.potential,InteractionStack.popped,alloc.vec.Vec.length] at budget ⊢
    omega
  have potential := le_trans (ActivatedPotentialResolution.decreases (InteractionStack.popped g rest) pruned remaining credits stacked mana) poppedBudget
  have payload : ActivatedPayload.Supported pruned.stack.val := by
    rw [stacked]
    exact ActivatedPayload.popped rest.val spell (stack ▸ domain.structural.payload)
  have protocolActive : pruned.priority.active = pruned.active := by
    rw [priority,active]
    exact domain.structural.protocol.active
  have protocolHolder : pruned.priority.holder = pruned.active := by
    rw [priority,active]
    exact domain.structural.protocol.active
  have pending : pruned.triggers.pending.val = [] := by
    obtain ⟨grave,r0,r1,_,_,_,pruning,_⟩ := post
    rw [pruning]
    change after.triggers.pending.val = []
    have frame := congrArg Game.triggers afterFrame.1
    rw [frame]
    exact domain.structural.triggers_empty
  have plain := LegacyPlainOrdinary.post after pruned spell afterState.1.plain cleaned
  rw [state]
  simp only [InteractionDamageResolution.finish]
  split_ifs
  all_goals exact ⟨⟨inventory,⟨fresh.below,fresh.unique⟩,allocation,payload,⟨protocolActive,fun _ => protocolHolder⟩,pending,domain.structural.legacy⟩,
    bounds,potential,⟨resource.nonnegative,resource.power,resource.toughness⟩,plain⟩

#print axioms resolves
end ActivatedDamageInvariant
