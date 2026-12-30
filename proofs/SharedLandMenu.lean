import InteractionGameCastMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandMenu
open OpeningActions OpeningTransition

noncomputable def land (c : cards.Card) : Bool := match (Mana.facts c).card_type with
  | .BasicLand => true
  | _ => false

theorem land_catalog_refines (c : cards.Card) (hc : c.val < 60) : cards.Card.is_land c = .ok (land c) := by
  unfold cards.Card.is_land
  rw [Mana.expanded_facts_refines c (by omega)]
  cases ht : (Mana.facts c).card_type <;> simp [land, ht, registry.CardType.Insts.CoreCmpPartialEqCardType.eq, registry.CardType.read_discriminant]

noncomputable def choice (played : Bool) (hand : List cards.Card) (i : Nat) : List Action :=
  match hand[i]? with
  | none => []
  | some card => if land card && !played then [.PlayLand (index i)] else []

noncomputable def menu (played : Bool) (hand : List cards.Card) (n : Nat) : List Action :=
  (List.range n).flatMap (choice played hand)

theorem choice_bound (played : Bool) (hand : List cards.Card) (i : Nat) : (choice played hand i).length ≤ 1 := by
  unfold choice
  split <;> simp_all
  split <;> simp

theorem menu_bound (played : Bool) (hand : List cards.Card) (n : Nat) : (menu played hand n).length ≤ n := by
  induction n with
  | zero => simp [menu]
  | succ n ih =>
    have hb := choice_bound played hand n
    simp only [menu, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append] at *
    omega

/-- Actual main-phase land scan, with no collapsed creature-casting or payment
    choices. Card bounds cover the complete internal spell fixture. -/
@[step] theorem scan_catalog (played : Bool) (s : Seat)
    (hh : s.hand.length ≤ 40) (hc : ∀ c ∈ s.hand.val, c.val < 60) :
    Game.decision_actions_loop1 played s (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = menu played s.hand.val s.hand.length ⦄ := by
  unfold Game.decision_actions_loop1
  apply loop.spec_decr_nat
    (fun x => s.hand.length - x.2.val)
    (fun x => x.2.val ≤ s.hand.length ∧ x.1.val = menu played s.hand.val x.2.val)
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length ≤ i.val := by
      change actions.val.length ≤ i.val
      rw [ha]
      exact menu_bound played s.hand.val i.val
    unfold Game.decision_actions_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len s.hand
    · have hidx : i.val < s.hand.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c, he⟩
      have hcard : c.val < 60 := hc c (by rw [he]; exact List.getElem_mem _)
      rw [land_catalog_refines c hcard]
      simp only [bind_ok]
      cases hlnd : land c <;> cases hp : played <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals step
      all_goals try step
      all_goals
        simp_all [menu, List.range_succ, List.flatMap_append, choice, List.getElem?_eq_getElem hidx, index]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = s.hand.length := by scalar_tac
      simpa [hend] using ha
  · simp [menu]

@[step] theorem scan_second_catalog (played : Bool) (s : Seat)
    (hh : s.hand.length ≤ 40) (hc : ∀ c ∈ s.hand.val, c.val < 60) :
    Game.decision_actions_loop7 played s (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = menu played s.hand.val s.hand.length ⦄ := by
  simpa only [Game.decision_actions_loop7, Game.decision_actions_loop1,
    Game.decision_actions_loop7.body, Game.decision_actions_loop1.body] using scan_catalog played s hh hc


#print axioms scan_catalog
#print axioms scan_second_catalog
end SharedLandMenu
