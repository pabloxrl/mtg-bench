import InteractionGameCastMenu

open Aeneas Aeneas.Std mtg_engine
namespace InteractionLandMenu
open OpeningActions OpeningTransition

noncomputable def land (c : cards.Card) : Bool := match (Mana.facts c).card_type with
  | .BasicLand => true
  | _ => false

theorem land_catalog_refines (c : cards.Card) (hc : c.val < 52) : cards.Card.is_land c = .ok (land c) := by
  unfold cards.Card.is_land
  rw [InteractionCasting.catalog_facts c (by omega)]
  cases ht : (Mana.facts c).card_type <;> simp [land, ht, registry.CardType.Insts.CoreCmpPartialEqCardType.eq, registry.CardType.read_discriminant]

theorem land_iff (c : cards.Card) (hc : c.val < 52) : land c = true ↔ TwoDeck.land c.val := by
  have eq := (land_catalog_refines c hc).symm.trans (Mana.catalog_land_refines c hc)
  have value : land c = decide (c.val = 0 ∨ c.val = 7 ∨ c.val = 19 ∨ c.val = 37) := by simpa using eq
  rw [value]
  simp [TwoDeck.land]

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
    (hh : s.hand.length ≤ 40) (hc : ∀ c ∈ s.hand.val, c.val < 52) :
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
      have hcard : c.val < 52 := hc c (by rw [he]; exact List.getElem_mem _)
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
    (hh : s.hand.length ≤ 40) (hc : ∀ c ∈ s.hand.val, c.val < 52) :
    Game.decision_actions_loop7 played s (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = menu played s.hand.val s.hand.length ⦄ := by
  simpa only [Game.decision_actions_loop7, Game.decision_actions_loop1,
    Game.decision_actions_loop7.body, Game.decision_actions_loop1.body] using scan_catalog played s hh hc

theorem land_refines (c : cards.Card) (hc : c.val < 37) : cards.Card.is_land c = .ok (land c) :=
  land_catalog_refines c (by omega)

@[step] theorem scan (played : Bool) (s : Seat)
    (hh : s.hand.length ≤ 40) (hc : ∀ c ∈ s.hand.val, c.val < 37) :
    Game.decision_actions_loop1 played s (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = menu played s.hand.val s.hand.length ⦄ := by
  apply scan_catalog played s hh
  intro c hc'; have h := hc c hc'; omega

@[step] theorem scan_second (played : Bool) (s : Seat)
    (hh : s.hand.length ≤ 40) (hc : ∀ c ∈ s.hand.val, c.val < 37) :
    Game.decision_actions_loop7 played s (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = menu played s.hand.val s.hand.length ⦄ := by
  apply scan_second_catalog played s hh
  intro c hc'; have h := hc c hc'; omega

theorem index_nat (n : Nat) (hn : n ≤ 40) : (index n).val = n := by
  have h := index_val (Usize.ofNat n (by scalar_tac))
  simpa using congrArg UScalar.val h

theorem selected (played : Bool) (hand : List cards.Card) (i : Usize)
    (hh : hand.length ≤ 40) (hm : Action.PlayLand i ∈ menu played hand hand.length) :
    ∃ c, hand[i.val]? = some c ∧ land c = true ∧ played = false := by
  simp only [menu, List.mem_flatMap, List.mem_range] at hm
  obtain ⟨j, hj, hm⟩ := hm
  unfold choice at hm
  split at hm
  · simp at hm
  · rename_i c he
    split at hm
    · rename_i allowed
      simp only [List.mem_cons, List.not_mem_nil, or_false, Action.PlayLand.injEq] at hm
      have hij : i.val = j := by rw [hm, index_nat j (by omega)]
      have flags : land c = true ∧ played = false := by simpa using allowed
      exact ⟨c, by simpa [hij] using he, flags⟩
    · simp at hm

theorem permanent_card (c : cards.Card) (hc : c.val < 37) (hl : land c = true) : c.val < 34 := by
  by_contra notold
  have hf := Mana.catalog_facts_refines c (by omega)
  have possible : c = 34#usize ∨ c = 35#usize ∨ c = 36#usize := by scalar_tac
  rcases possible with rfl | rfl | rfl <;>
    simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
    simp [land,← hf] at hl

theorem nondamage_card (c : cards.Card) (hc : c.val < 37)
    (hv : ∀ a b, (Mana.facts c).ability ≠ .Damage a b) : c.val < 34 := by
  by_contra notold
  have hf := Mana.catalog_facts_refines c (by omega)
  have possible : c = 34#usize ∨ c = 35#usize ∨ c = 36#usize := by scalar_tac
  rcases possible with rfl | rfl | rfl <;>
    simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf
  · exact hv 2#u16 0#u16 (by simp [← hf])
  · exact hv 3#u16 0#u16 (by simp [← hf])
  · exact hv 2#u16 1#u16 (by simp [← hf])

end InteractionLandMenu
