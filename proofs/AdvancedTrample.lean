import SpellCharacteristics
import AdvancedGrant
import AdvancedKeywords
import AdvancedSurvivors

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedTrample
open AdvancedSurvivors

theorem toughness_facts (c : cards.Card) (hc : c.val < 52) :
    (Mana.facts c).toughness.val = TwoDeck.toughness c.val := by
  have hf : ∀ i : Fin 52, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
      f.toughness.val = TwoDeck.toughness i.val := by
    intro i f h
    fin_cases i <;> simp [cards.Card.facts, cards.CATALOG, Array.index_usize] at h <;>
      subst f <;> decide +kernel
  exact hf ⟨c.val, hc⟩ (Mana.facts c) (Mana.catalog_facts_refines c hc)

def lethalAt (g : Game) (c : Combat) (source : Permanent) (j : Nat) : Bool :=
  match (board g (Foundation.other g.active)).val.find? (fun p => p.id == c.blockers.val[j]!) with
  | none => false
  | some p => AdvancedKeywords.lethalAllocation (TwoDeck.deathtouch source.card.val || source.temporary.grants.deathtouch)
      (((TwoDeck.toughness p.card.val : Int) + p.temporary.toughness.val).toNat) p.damage.val (c.assigned.val[j]!).val

def allLethal (g : Game) (c : Combat) (source : Permanent) (n : Nat) : Bool :=
  (List.range n).all (lethalAt g c source)

theorem all_succ (g : Game) (c : Combat) (source : Permanent) (n : Nat) :
    allLethal g c source (n + 1) = (allLethal g c source n && lethalAt g c source n) := by
  simp [allLethal, List.range_succ]

@[step] theorem lethal_loop (g : Game) (c : Combat) (source : Permanent)
    (hsource : source.card.val < 52) (hlen : c.blockers.length ≤ 40)
    (hassign : c.assigned.length = c.blockers.length)
    (hb : (board g (Foundation.other g.active)).length ≤ 40)
    (hu : ∀ p ∈ (board g (Foundation.other g.active)).val,
      ∀ q ∈ (board g (Foundation.other g.active)).val, p.id = q.id → p = q)
    (hc : ∀ p ∈ (board g (Foundation.other g.active)).val, p.card.val < 52)
    (ht : ∀ p ∈ (board g (Foundation.other g.active)).val,
      (Mana.facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767) :
    Game.can_assign_player_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
      g.mulligans g.bottom g.outcome c.blockers c.assigned source 0#usize true
      ⦃ r => r = allLethal g c source c.blockers.length ⦄ := by
  unfold Game.can_assign_player_loop0
  apply loop.spec_decr_nat
    (fun x => c.blockers.length - x.1.val)
    (fun x => x.1.val ≤ c.blockers.length ∧ x.2 = allLethal g c source x.1.val)
  · rintro ⟨j, legal⟩ ⟨hj, hlegal⟩
    dsimp only at hj hlegal
    unfold Game.can_assign_player_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len c.blockers
    · have hidx : j.val < c.blockers.val.length := by scalar_tac
      have haidx : j.val < c.assigned.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [Foundation.player_other_refines]
      simp only [bind_ok]
      step as ⟨id, hid⟩
      step with CombatLookup.permanent_total g (Foundation.other g.active) id hb hu as ⟨found, hf⟩
      simp only [hf]
      cases hfind : (board g (Foundation.other g.active)).val.find? (fun p => p.id == id) with
      | none =>
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == id) = none from hfind, bind_ok]
        have hat : lethalAt g c source j.val = false := by simp [lethalAt, getElem!_pos, hidx, ← hid, hfind]
        step as ⟨next, hn⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simp [hn, all_succ, hat]
      | some p =>
        have hp : p ∈ (board g (Foundation.other g.active)).val := List.mem_of_find?_eq_some hfind
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == id) = some p from hfind, bind_ok]
        cases hl : legal
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          step as ⟨next, hn⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          simp [hn, all_succ, ← hlegal, hl]
        · simp only [↓reduceIte]
          rw [SpellCharacteristics.permanent_keywords_refines source _ (Keywords.catalog_characteristics_refines source.card hsource)]
          simp only [bind_ok]
          step with SpellCharacteristics.lethal_toughness_refines p (Mana.facts p.card)
            (Mana.catalog_facts_refines p.card (hc p hp)) (ht p hp).1 (ht p hp).2 as ⟨threshold, hthreshold⟩
          step as ⟨assigned, hassigned⟩
          step with AdvancedKeywords.lethal_refines (SpellCharacteristics.grants (Keywords.characteristics source.card.val) source.temporary.grants)
            threshold p.damage assigned as ⟨lethal, hlethal⟩
          step as ⟨next, hn⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          simp [hn, all_succ, ← hlegal, hl, hlethal, lethalAt, getElem!_pos, hidx, haidx,
            ← hid, hfind, hassigned, hthreshold, SpellCharacteristics.grants, Keywords.characteristics, toughness_facts p.card (hc p hp)]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : j.val = c.blockers.length := by scalar_tac
      simpa [he] using hlegal
  · simp [allLethal]

def permitted (g : Game) (c : Combat) : Bool :=
  match (board g g.active).val.find? (fun p => p.id == c.attacker) with
  | none => false
  | some p => (p.temporary.grants.trample || AdvancedGrant.available g p.card) && allLethal g c p c.blockers.length

/-- Actual menu predicate: the source has trample and every currently blocking
    creature receives lethal allocation. There is no ordering premise. -/
@[step] theorem can_assign_player (g : Game) (c : Combat)
    (hlen : c.blockers.length ≤ 40) (hassign : c.assigned.length = c.blockers.length)
    (hb : ∀ player, (board g player).length ≤ 40)
    (hu : ∀ player, ∀ p ∈ (board g player).val,
      ∀ q ∈ (board g player).val, p.id = q.id → p = q)
    (hc : ∀ player, ∀ p ∈ (board g player).val, p.card.val < 52)
    (htough : ∀ player, ∀ p ∈ (board g player).val,
      (Mana.facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767) :
    Game.can_assign_player g c ⦃ r => r = permitted g c ⦄ := by
  unfold Game.can_assign_player
  step with CombatLookup.permanent_total g g.active c.attacker (hb g.active) (hu g.active) as ⟨found, hf⟩
  simp only [hf]
  cases hfind : (board g g.active).val.find? (fun p => p.id == c.attacker) with
  | none =>
    simp [show (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) = none from hfind,
      permitted, hfind]
  | some p =>
    have hp : p ∈ (board g g.active).val := List.mem_of_find?_eq_some hfind
    simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) = some p from hfind, bind_ok]
    rw [SpellCharacteristics.permanent_keywords_refines p _
      (Keywords.catalog_characteristics_refines p.card (hc g.active p hp))]
    simp only [bind_ok, SpellCharacteristics.grants, Keywords.characteristics]
    have loop0 := lethal_loop g c p (hc g.active p hp) hlen hassign
      (hb (Foundation.other g.active)) (hu (Foundation.other g.active))
      (hc (Foundation.other g.active)) (htough (Foundation.other g.active))
    have same : Game.can_assign_player_loop1 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
        g.land_played g.priority_point g.mana g.stack g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
        g.mulligans g.bottom g.outcome c.blockers c.assigned p.id p.card p.tapped p.sick p.damage p.temporary 0#usize true =
      Game.can_assign_player_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
        g.land_played g.priority_point g.mana g.stack g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
        g.mulligans g.bottom g.outcome c.blockers c.assigned p 0#usize true := by
      unfold Game.can_assign_player_loop1 Game.can_assign_player_loop0
      congr 1
    split_ifs with htemp
    · apply WP.spec_mono loop0
      intro r hr
      have enabled : (p.temporary.grants.trample || AdvancedGrant.available g p.card) = true := by
        simp only [Bool.or_eq_true] at htemp ⊢
        rcases htemp with h | h
        · exact Or.inr (by simp [AdvancedGrant.available, h])
        · exact Or.inl h
      simpa only [permitted, hfind, enabled, Bool.true_and] using hr
    · step with AdvancedGrant.attacker_trample g p.card (hc g.active p hp) (hc g.active) as ⟨trample,htrample⟩
      simp only [htrample]
      split_ifs with ht
      · rw [same]
        apply WP.spec_mono loop0
        intro r hr
        simpa [permitted, hfind, ht] using hr
      · have noGrant : p.temporary.grants.trample = false := by
          cases h : p.temporary.grants.trample <;> simp_all
        simp [permitted, hfind, ht, noGrant]

end AdvancedTrample
