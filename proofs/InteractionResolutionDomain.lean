import DeploymentResolveInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResolutionDomain

/-- The selected internal real-card programs have at most three total damage. -/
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

theorem ready {decks g} (h : DeploymentInvariant.Inv decks g) (budget : Nat) (bound : budget ≤ 3) :
    InteractionEffects.Ready g budget := by
  have domain := CombatSnapshot.domain h
  have player : ∀ player, InteractionEffects.BoardReady (CombatSnapshot.seatAt g player).board budget := by
    intro player
    refine ⟨domain.boards player,domain.cards player,domain.ids player,domain.unique_boards player,
      (fun p hp => LegacyCharacteristics.toughness p (domain.physical player p hp) (domain.counters player p hp)
        ((AdvancedGameDomain.resolution h).toughnessBudget player p hp).1
        ((AdvancedGameDomain.resolution h).toughnessBudget player p hp).2),?_⟩
    intro p member
    have marked := domain.marked_bound player p member
    omega
  intro i
  fin_cases i
  · exact player .One
  · exact player .Two

/-- The card on the stack supplies capacity only in its controller's graveyard. -/
theorem grave_capacity {decks g} (h : DeploymentInvariant.Inv decks g)
    (spell : StackSpell) (member : spell ∈ g.stack.val) :
    (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.length < 40 := by
  have total := DeploymentState.seat_total_with_stack (h.valid.1 (TwoDeck.player spell.controller))
  have owns : (spell.card.val,TwoDeck.player spell.controller) ∈
      (TwoDeck.abstract g).stack.filter (fun s => s.2 == TwoDeck.player spell.controller) := by
    simp only [List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨spell,member,rfl⟩,by simp⟩
  have pos := List.length_pos_of_mem owns
  simp only [TwoDeck.abstract,TwoDeck.seat,List.length_map] at total
  change 0 < ((TwoDeck.abstract g).stack.filter (fun s => s.2 == TwoDeck.player spell.controller)).length at pos
  change (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.val.length < 40
  simp only [TwoDeck.abstract] at pos
  omega

/-- All input conditions of actual damage resolution follow from the common
    structural invariant and the selected supported stack spell. -/
@[step] theorem damage {decks g} (h : DeploymentInvariant.Inv decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none) (stack : g.stack.val = rest.val ++ [spell])
    (first second : U16) (ability : (Mana.facts spell.card).ability = .Damage first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ∃ pruned,
      r = InteractionDamageResolution.finish pruned ∧
      pruned.active = g.active ∧ pruned.stack = rest ∧ pruned.mana = g.mana ∧
      pruned.priority = (InteractionStack.popped g rest).priority ∧
      (∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
        AdvancedDeaths.dead (Array.repeat 240#usize false) p = false) ∧
      ∃ after, InteractionEffects.Effects (InteractionStack.popped g rest) spell.targets first second after ∧
        InteractionResolutionState.Post after spell pruned ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have supported := DeploymentResolveInvariant.stack_supported h spell member
  have domain := CombatSnapshot.domain h
  apply InteractionDamageComplete.resolves_detailed (InteractionStack.popped g rest) spell first second ordinary
    (damage_supported spell.card supported first second ability) ability
    (ready h _ (damage_bound spell.card supported first second ability)) ?_
    (grave_capacity h spell member) (CombatInvariant.combat_bound (g := g) h) ?_
  · intro i
    fin_cases i
    · exact domain.graves .One
    · exact domain.graves .Two
  · intro c member
    exact (domain.references c member).2.1

end InteractionResolutionDomain
