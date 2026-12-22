import ActivatedCoreHistory
import ActivatedAcceptedEffect

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedHealthy

/-- Battlefield objects have a permanent definition and survive the current
    state-based check. This condition is stronger than an arithmetic damage cap. -/
def Object (p : Permanent) : Prop :=
  SpellBoardTypes.Allowed p.card.val ∧
  (TwoDeck.land p.card.val ∨ p.damage.val < (((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val).toNat)

def Valid (g : Game) : Prop := ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, Object p

theorem types (g : Game) (h : Valid g) : SpellBoardTypes.Valid g := fun i p hp => (h i p hp).1

theorem seats (g r : Game) (h : Valid g) (same : r.seats = g.seats) : Valid r := by
  simpa only [Valid,same] using h

theorem stable (p : Permanent) (tap : Bool) (h : Object p) : Object {p with tapped := tap} := h

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Valid g := by
  intro i p member
  have empty : g.seats.val[i.val].board.val = [] := (h.seats i).board
  rw [empty] at member
  contradiction

theorem surviving (board : List Permanent) (dt : Array Bool 80#usize)
    (cards : ∀ p ∈ board, p.card.val < 52)
    (allowed : ∀ p ∈ board, SpellBoardTypes.Allowed p.card.val)
    (p : Permanent) (member : p ∈ SpellStateBased.survivors dt board) : Object p := by
  obtain ⟨present,alive⟩ := List.mem_filter.mp member
  refine ⟨allowed p present,?_⟩
  by_cases land : SpellTargets.land (Mana.facts p.card).card_type = true
  · exact Or.inl ((ActivatedCombatDamage.land_iff p.card (cards p present)).mpr land)
  · have notLand : SpellTargets.land (Mana.facts p.card).card_type = false := Bool.eq_false_iff.mpr land
    simp [SpellStateBased.dead,notLand] at alive
    right
    omega

theorem post (g pruned : Game) (h : SpellBoardTypes.Valid g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (effect : ActivatedPost.Post g pruned) : Valid pruned := by
  obtain ⟨s0,s1,h0,h1,frame,combat⟩ := effect
  have zero := surviving g.seats.val[0].board.val (Array.repeat 80#usize false) (cards 0) (h 0)
  have one := surviving g.seats.val[1].board.val (Array.repeat 80#usize false) (cards 1) (h 1)
  rw [← h0.2.2.2.2] at zero
  rw [← h1.2.2.2.2] at one
  rw [frame]
  intro i
  fin_cases i <;> simp [ActivatedPost.cleared,Array.set_val_eq]
  · exact zero
  · exact one

theorem ordinary_post (g pruned : Game) (spell : StackSpell) (h : SpellBoardTypes.Valid g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (effect : SpellPost.Post g spell pruned) : Valid pruned := by
  obtain ⟨grave,s0,s1,_,h0,h1,frame,combat⟩ := effect
  let added : Game := {g with seats := SpellPost.seated g spell grave}
  apply post added pruned ?_ ?_ ⟨s0,s1,h0,h1,frame,combat⟩
  · intro i
    simpa only [added,ActivatedDamagePost.seated_board] using h i
  · intro i
    simpa only [added,ActivatedDamagePost.seated_board] using cards i

theorem cards_retained (g r : Game)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (retained : SpellObjects.Retained g r) :
    ∀ i : Fin 2, ∀ p ∈ r.seats.val[i.val].board.val, p.card.val < 52 := by
  intro i p hp
  obtain ⟨q,hq,same⟩ := List.mem_map.mp ((retained i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have card := congrArg Prod.snd same
  change q.card.val = p.card.val at card
  exact card ▸ cards i q hq

theorem program_finish (g : Game) (controller : Player) (failed : Bool) (h : Valid g) :
    Valid (SpellProgram.finish g controller failed) := by
  apply seats g _ h
  simp only [SpellProgram.finish]
  split_ifs <;> rfl

theorem program (g after pruned : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : SpellBoardTypes.Valid g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (execution : SpellProgram.Executed g after spell program first second failed)
    (cleaned : ActivatedPost.Post after pruned) :
    Valid (SpellProgram.finish pruned spell.controller failed) := by
  exact program_finish pruned spell.controller failed
    (post after pruned (SpellBoardTypes.executed g after spell program first second failed h execution)
      (cards_retained g after cards (SpellObjects.executed g after spell program first second failed execution)) cleaned)

theorem ordinary_program (g after pruned : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : SpellBoardTypes.Valid g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (execution : SpellProgram.Executed g after spell program first second failed)
    (cleaned : SpellPost.Post after spell pruned) :
    Valid (SpellProgram.finish pruned spell.controller failed) := by
  exact program_finish pruned spell.controller failed
    (ordinary_post after pruned spell (SpellBoardTypes.executed g after spell program first second failed h execution)
      (cards_retained g after cards (SpellObjects.executed g after spell program first second failed execution)) cleaned)

theorem damage_surviving (board : List Permanent) (dt : Array Bool 80#usize)
    (allowed : ∀ p ∈ board, SpellBoardTypes.Allowed p.card.val)
    (p : Permanent) (member : p ∈ AdvancedDeaths.survivors dt board) : Object p := by
  obtain ⟨present,alive⟩ := (AdvancedDeaths.survivor_origin dt board p).mp member
  refine ⟨allowed p present,?_⟩
  simp only [AdvancedDeaths.dead,Bool.and_eq_false_iff,Bool.not_eq_false',
    Bool.or_eq_false_iff,decide_eq_false_iff_not,not_le] at alive
  rcases alive with land | survived
  · left
    simpa [TwoDeck.land,or_assoc] using land
  · exact Or.inr survived.1

theorem damage_alive (p : Permanent) (dt : Array Bool 80#usize)
    (alive : AdvancedDeaths.dead dt p = false) :
    TwoDeck.land p.card.val ∨ p.damage.val < (((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val).toNat := by
  simp only [AdvancedDeaths.dead,Bool.and_eq_false_iff,Bool.not_eq_false',
    Bool.or_eq_false_iff,decide_eq_false_iff_not,not_le] at alive
  rcases alive with land | survived
  · left
    simpa [TwoDeck.land,or_assoc] using land
  · exact Or.inr survived.1

theorem combat (g r : Game) (h : Valid g) (effect : AdvancedResolve.Effect g r) : Valid r := by
  have allowed := SpellBoardTypes.keys g r (types g h) (ActivatedCombatState.retained g r effect)
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,ho0,ho1,frame⟩ := effect
  intro i p hp
  refine ⟨allowed i p hp,?_⟩
  rw [frame] at hp
  fin_cases i <;> simp [Array.set_val_eq] at hp
  · rw [ho0.board] at hp
    exact damage_alive p _ ((AdvancedDeaths.survivor_origin _ _ p).mp hp).2
  · rw [ho1.board] at hp
    exact damage_alive p _ ((AdvancedDeaths.survivor_origin _ _ p).mp hp).2

theorem damage_post (g pruned : Game) (spell : StackSpell) (h : SpellBoardTypes.Valid g)
    (effect : InteractionResolutionState.Post g spell pruned) : Valid pruned := by
  obtain ⟨grave,s0,s1,_,h0,h1,frame,combat⟩ := effect
  have seated : ∀ i : Fin 2, (InteractionResolutionState.seated g spell grave).val[i.val].board = g.seats.val[i.val].board :=
    ActivatedDamagePost.seated_board g spell grave
  have all : ∀ i : Fin 2, ∀ p ∈ (InteractionResolutionState.seated g spell grave).val[i.val].board.val, SpellBoardTypes.Allowed p.card.val := by
    intro i
    rw [seated i]
    exact h i
  have zero := damage_surviving _ (Array.repeat 80#usize false) (all 0)
  have one := damage_surviving _ (Array.repeat 80#usize false) (all 1)
  norm_num only [Fin.val_zero,Fin.val_one] at zero one
  rw [← h0.2.2.2.2] at zero
  rw [← h1.2.2.2.2] at one
  rw [frame]
  intro i
  fin_cases i <;> simp [InteractionResolutionState.cleared,Array.set_val_eq]
  · exact zero
  · exact one

#print axioms combat
#print axioms damage_post
#print axioms opening
#print axioms surviving
#print axioms post
#print axioms ordinary_post
#print axioms program
#print axioms ordinary_program
#print axioms damage_surviving
end ActivatedHealthy
