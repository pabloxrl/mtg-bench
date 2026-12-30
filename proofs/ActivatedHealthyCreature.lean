import ActivatedHealthyCleanup

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedHealthy

/-- The selected registry only allocates permanent definitions on the ordinary
    non-program, non-damage resolution branch. -/
theorem permanent_definition (card : cards.Card) (registered : card.val < 52)
    (damage : ∀ a b, (Mana.facts card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts card).ability ≠ .Spell p) :
    SpellBoardTypes.Allowed card.val := by
  have all : ∀ i : Fin 52, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
      (∀ a b, f.ability ≠ .Damage a b) → (∀ p, f.ability ≠ .Spell p) →
      SpellBoardTypes.Allowed i.val := by
    intro i f hf hd hp
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst f <;> simp_all [SpellBoardTypes.Allowed,TwoDeck.land,TwoDeck.toughness]
    · exact hd 2#u16 0#u16 rfl rfl
    · exact hd 3#u16 0#u16 rfl rfl
    · exact hd 2#u16 1#u16 rfl rfl
  exact all ⟨card.val,registered⟩ (Mana.facts card)
    (Mana.catalog_facts_refines card registered) damage program

theorem allocated (g : Game) (controller : Player) (after : Seat) (p : Permanent)
    (h : Valid g) (fresh : Object p)
    (board : after.board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).board.val ++ [p]) :
    Valid {g with seats := g.seats.set (OpeningTransition.actorIndex controller) after} := by
  intro i q hq
  fin_cases i <;> cases hc : controller
  all_goals
    simp [OpeningTransition.actorIndex,Array.set_val_eq,board,TwoDeck.atPlayer,TwoDeck.player,hc] at hq
  · rcases hq with hq | rfl
    · exact h 0 q hq
    · exact fresh
  · exact h 0 q hq
  · exact h 1 q hq
  · rcases hq with hq | rfl
    · exact h 1 q hq
    · exact fresh

theorem creature (g r : Game) (spell : StackSpell) (h : Valid g)
    (registered : spell.card.val < 52)
    (damage : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p)
    (effect : InteractionResolver.CreatureResult g spell r) : Valid r := by
  obtain ⟨board,next,_,hb,rfl⟩ := effect
  apply allocated g spell.controller _ _ h ?_ hb
  have permitted := permanent_definition spell.card registered damage program
  refine ⟨permitted,?_⟩
  rcases permitted with land | positive
  · exact Or.inl land
  · right
    have base := (AdvancedPostSeat.toughness_facts spell.card registered).1
    simpa [PermanentToughness.effective,PermanentToughness.printed,spells.Temporary.NONE,base] using positive

#print axioms permanent_definition
#print axioms creature
end ActivatedHealthy
