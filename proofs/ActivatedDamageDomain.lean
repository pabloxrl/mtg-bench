import ActivatedCreature
import InteractionDamageComplete

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageDomain

theorem damage_bound (card : cards.Card) (supported : card.val < 52) (first second : U16)
    (ability : (Mana.facts card).ability = .Damage first second) : first.val + second.val ≤ 3 := by
  have checked : ∀ i : Fin 52, ∀ a b : U16,
      (Mana.facts (Usize.ofNat i.val (by scalar_tac))).ability = .Damage a b → a.val + b.val ≤ 3 := by
    intro i a b ability
    fin_cases i <;> simp [Mana.facts,Mana.catalog,cards.CATALOG] at ability
    all_goals obtain ⟨rfl,rfl⟩ := ability; decide +kernel
  exact checked ⟨card.val,supported⟩ first second ability

/-- The selected damage constructor occurs only in the three compact catalog
    definitions; full-program cards use the separate typed-program branch. -/
theorem damage_supported (card : cards.Card) (supported : card.val < 52) (first second : U16)
    (ability : (Mana.facts card).ability = .Damage first second) : card.val < 37 := by
  have checked : ∀ i : Fin 52, ∀ a b : U16,
      (Mana.facts (Usize.ofNat i.val (by scalar_tac))).ability = .Damage a b → i.val < 37 := by
    intro i a b
    fin_cases i <;> simp [Mana.facts,Mana.catalog,cards.CATALOG]
  exact checked ⟨card.val,supported⟩ first second ability

theorem ready (g : Game) (spell : StackSpell) (h : SpellDomain.Boundary g spell)
    (room : ActivatedDamageBound.Room g) (amount : Nat) (small : amount ≤ 3) :
    InteractionEffects.Ready g amount := by
  intro i
  have zones := h.zones i
  refine ⟨by change g.seats.val[i.val].board.length ≤ 40; omega,h.cards i,?_,SpellDomain.unique g h.identities i,?_,?_⟩
  · intro p hp
    have member : p.id.val ∈ InteractionIdentity.ids g := by
      fin_cases i <;> simp [InteractionIdentity.ids,List.mem_map] <;> aesop
    have below := h.identities.below p.id.val member
    have capacity := h.capacity
    omega
  · intro p hp
    have base := SpellRegistry.base_toughness p.card (h.cards i p hp)
    have printed : (PermanentToughness.printed p).val ≤ 7 := by
      cases token : p.token <;> simp [PermanentToughness.printed,token] <;> exact base
    have counters := h.counters i p hp
    have stats := h.temporary i p hp
    simp only [SpellTemporaryBounds.Stats] at stats
    refine ⟨by omega,by omega,by omega,?_⟩
    simp only [PermanentToughness.effective]
    omega
  · exact fun p hp => ActivatedDamageBound.margin g room amount (by omega) i p hp

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (first second : U16) (definition : (Mana.facts spell.card).ability = .Damage first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ∃ pruned,
      r = InteractionDamageResolution.finish pruned ∧
      pruned.active = g.active ∧ pruned.stack = rest ∧ pruned.mana = g.mana ∧
      pruned.priority = (InteractionStack.popped g rest).priority ∧
      (∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
        AdvancedDeaths.dead (Array.repeat 240#usize false) p = false) ∧
      ∃ after, InteractionEffects.Effects (InteractionStack.popped g rest) spell.targets first second after ∧
        InteractionResolutionState.Post after spell pruned ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
  have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack ordinary combat blockers
  have room := (ActivatedBoardFrames.components g domain.bounds).2.1
  apply InteractionDamageComplete.resolves_detailed (InteractionStack.popped g rest) spell first second ordinary
    (damage_supported spell.card registered first second definition) definition
    (ready _ spell boundary room _ (damage_bound spell.card registered first second definition)) ?_ ?_ combat blockers
  · intro i
    have zones := boundary.zones i
    change (InteractionStack.popped g rest).seats.val[i.val].graveyard.length ≤ 40
    omega
  · have reserve := boundary.reserved
    dsimp only at reserve
    omega

#print axioms ready
#print axioms resolves
end ActivatedDamageDomain
