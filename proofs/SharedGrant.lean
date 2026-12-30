import Keywords
import Mana

open Aeneas Aeneas.Std mtg_engine
namespace SharedGrant

/-- The approved static program is active in its controller's graveyard and
    requires a Forest. No tapped-state or summoning-sickness condition applies. -/
def available (g : Game) (source : cards.Card) : Bool :=
  TwoDeck.trample source.val ||
    ((TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).graveyard.val.any (fun c => c.val == 32) &&
     (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.any (fun p => (p.token.isNone && p.card.val == 0)))

@[simp] theorem grant_card (c : cards.Card) :
    cards.Card.grants_graveyard_trample c = .ok (c.val == 32) := by
  by_cases hc : c.val < 60
  · have hf : ∀ i : Fin 60, cards.Card.grants_graveyard_trample (Usize.ofNat i.val (by scalar_tac)) = .ok (i.val == 32) := by
      intro i
      fin_cases i <;> simp [cards.Card.grants_graveyard_trample, cards.DEFINITION_BOUND, cards.Card.facts, cards.CATALOG, Array.index_usize]
    exact hf ⟨c.val,hc⟩
  · have hn : c.val ≠ 32 := by omega
    simp [cards.Card.grants_graveyard_trample, cards.DEFINITION_BOUND, hc,hn]

@[simp] theorem forest_card (c : cards.Card) (hc : c.val < 60) :
    Aeneas.Std.bind (cards.Card.is_land c) (fun land =>
      if land then Aeneas.Std.bind (cards.Card.facts c) (fun f =>
        cards.Color.Insts.CoreCmpPartialEqColor.eq f.color .Green)
      else .ok false) = .ok (c.val == 0) := by
  have hf : ∀ i : Fin 60,
      Aeneas.Std.bind (cards.Card.is_land (Usize.ofNat i.val (by scalar_tac))) (fun land =>
        if land then Aeneas.Std.bind (cards.Card.facts (Usize.ofNat i.val (by scalar_tac))) (fun f =>
          cards.Color.Insts.CoreCmpPartialEqColor.eq f.color .Green)
        else .ok false) = .ok (i.val == 0) := by
    intro i
    fin_cases i <;> simp [cards.Card.is_land, cards.Card.facts, cards.CATALOG, Array.index_usize]
  exact hf ⟨c.val,hc⟩

theorem forest_permanent (p : Permanent) (hc : p.card.val < 60) :
    (if core.option.Option.is_none p.token then
      Aeneas.Std.bind (cards.Card.is_land p.card) (fun isLand =>
        if isLand then Aeneas.Std.bind (cards.Card.facts p.card) (fun facts =>
          cards.Color.Insts.CoreCmpPartialEqColor.eq facts.color .Green)
        else .ok false)
    else .ok false) = .ok (p.token.isNone && p.card.val == 0) := by
  cases ht : p.token with
  | none => simpa only [ht, core.option.Option.is_none, Option.isNone_none, ↓reduceIte, Bool.true_and] using forest_card p.card hc
  | some definition => simp only [ht, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

@[step] theorem grave_loop (seat : Seat) :
    Game.attacker_trample_loop0 seat false 0#usize ⦃ r =>
      r.1 = seat.board ∧ r.2 = seat.graveyard.val.any (fun c => c.val == 32) ⦄ := by
  have hb := seat.graveyard.property
  unfold Game.attacker_trample_loop0
  apply loop.spec_decr_nat
    (fun x => seat.graveyard.length - x.2.val)
    (fun x => x.2.val ≤ seat.graveyard.length ∧
      x.1 = (seat.graveyard.val.take x.2.val).any (fun c => c.val == 32))
  · rintro ⟨grant,i⟩ ⟨hi,hg⟩
    dsimp only at hi hg
    unfold Game.attacker_trample_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len seat.graveyard
    · have hidx : i.val < seat.graveyard.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hn : (seat.graveyard.val.take (i.val+1)).any (fun c => c.val == 32) =
          (grant || (seat.graveyard.val[i.val]).val == 32) := by
        rw [List.take_add_one,List.getElem?_eq_getElem hidx]
        simp only [Option.toList_some,List.any_append,List.any_cons,List.any_nil,Bool.or_false,← hg]
      cases hgrant : grant
      · simp only [Bool.false_eq_true,↓reduceIte]
        step as ⟨c,hc⟩
        simp only [grant_card,bind_ok]
        step as ⟨next,hnext⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simpa [hnext,hgrant,hc] using hn.symm
      · simp only [↓reduceIte,bind_ok]
        step as ⟨next,hnext⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simpa [hnext,hgrant] using hn.symm
    · have he : i.val = seat.graveyard.length := by scalar_tac
      simp [hlt, he, List.take_length] at hg ⊢
      exact hg
  · simp

@[step] theorem forest_loop (v : alloc.vec.Vec Permanent)
    (hc : ∀ p ∈ v.val, p.card.val < 60) :
    Game.attacker_trample_loop1 v false 0#usize ⦃ r =>
      r = v.val.any (fun p => (p.token.isNone && p.card.val == 0)) ⦄ := by
  have hb := v.property
  unfold Game.attacker_trample_loop1
  apply loop.spec_decr_nat
    (fun x => v.length - x.2.val)
    (fun x => x.2.val ≤ v.length ∧ x.1 = (v.val.take x.2.val).any (fun p => (p.token.isNone && p.card.val == 0)))
  · rintro ⟨forest,j⟩ ⟨hj,hf⟩
    dsimp only at hj hf
    unfold Game.attacker_trample_loop1.body
    by_cases hlt : j < alloc.vec.Vec.len v
    · have hidx : j.val < v.val.length := by scalar_tac
      simp only [hlt,↓reduceIte]
      step as ⟨p,hp⟩
      have hpc : p.card.val < 60 := hc p (by rw [hp]; exact List.getElem_mem _)
      have hn : (v.val.take (j.val+1)).any (fun p => (p.token.isNone && p.card.val == 0)) = (forest || (p.token.isNone && p.card.val == 0)) := by
        rw [List.take_add_one,List.getElem?_eq_getElem hidx]
        simp only [Option.toList_some,List.any_append,List.any_cons,List.any_nil,Bool.or_false,← hf,hp]
      cases hforest : forest
      · simp only [Bool.false_eq_true,↓reduceIte]
        erw [forest_permanent p hpc]
        simp only [bind_ok]
        step as ⟨next,hnext⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simpa [hnext,hforest] using hn.symm
      · simp only [↓reduceIte,bind_ok]
        step as ⟨next,hnext⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simpa [hnext,hforest] using hn.symm
    · have he : j.val = v.length := by scalar_tac
      simp [hlt,he,List.take_length] at hf ⊢
      exact hf
  · simp

@[step] theorem attacker_trample (g : Game) (source : cards.Card) (hs : source.val < 60)
    (hc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val, p.card.val < 60) :
    Game.attacker_trample g source ⦃ r => r = available g source ⦄ := by
  unfold Game.attacker_trample
  rw [Keywords.expanded_characteristics_refines source hs]
  simp only [bind_ok,Keywords.characteristics]
  split_ifs with ht
  · simp [available,ht]
  · rw [Foundation.player_index_refines]
    simp only [bind_ok]
    have he : Array.index_usize g.seats (match g.active with | .One => 0#usize | .Two => 1#usize) =
        .ok (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)) := by
      cases g.active <;> simp [Array.index_usize,TwoDeck.atPlayer,TwoDeck.player]
    erw [he]
    simp only [bind_ok]
    step with grave_loop (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)) as ⟨v,grant,hboard,hgrant⟩
    simp only [hboard]
    step with forest_loop _ hc as ⟨forest,hforest⟩
    cases hg : grant <;> simp [available,ht,← hgrant,← hforest,hg]

#print axioms attacker_trample
end SharedGrant
