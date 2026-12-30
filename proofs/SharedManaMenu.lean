import InteractionManaMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedManaMenu
open InteractionManaMenu
noncomputable section

set_option maxHeartbeats 400000 in
/-- The legacy action is the same typed transaction as other activations. -/
@[step] theorem basic_source_payment (p : Permanent) (pool : interaction.ManaPool)
    (hc : p.card.val < 60) :
    activated.Permanent.basic_mana_payment p pool ⦃ r =>
      r.isSome = true ↔ available pool p ⦄ := by
  have all : ∀ (c : Fin 60) (id : U8) (tapped sick : Bool) (damage plus_one_counters : U16)
      (temporary : spells.Temporary),
      activated.Permanent.basic_mana_payment
        { id, card := Usize.ofNat c.val (by scalar_tac), token := none, tapped, sick, damage, plus_one_counters, temporary } pool
        ⦃ r => r.isSome = true ↔ available pool
          { id, card := Usize.ofNat c.val (by scalar_tac), token := none, tapped, sick, damage, plus_one_counters, temporary } ⦄ := by
    intro c id tapped sick damage plus_one_counters temporary
    fin_cases c <;>
      simp [activated.Permanent.basic_mana_payment, Permanent.intrinsic_ability, Permanent.is_land, cards.Card.is_land, registry.CardType.Insts.CoreCmpPartialEqCardType.eq, registry.CardType.read_discriminant, activated.Card.activation,
        cards.Card.facts, cards.CATALOG, Array.index_usize, Permanent.activation_source,
        Permanent.keywords, cards.Card.keywords, keywords.Keywords.NONE, spells.union,
        interaction.ManaPool.empty, available, kind, Mana.facts, Mana.catalog, WP.spec_ok]
    · simpa only [ActivatedMana.basic, ActivatedMana.zeroCost, ActivatedMana.zeroPool, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 0 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 3 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 1 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), Option.getD_some] using
          ActivatedMana.prepare_basic ⟨4, by decide⟩
            { creature := false, tapped, sick, haste := temporary.grants.haste } pool rfl
    · simpa only [ActivatedMana.basic, ActivatedMana.zeroCost, ActivatedMana.zeroPool, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 0 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 3 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 1 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), Option.getD_some] using
          ActivatedMana.prepare_basic ⟨0, by decide⟩
            { creature := false, tapped, sick, haste := temporary.grants.haste } pool rfl
    · simpa only [ActivatedMana.basic, ActivatedMana.zeroCost, ActivatedMana.zeroPool, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 0 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 3 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 1 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), Option.getD_some] using
          ActivatedMana.prepare_basic ⟨3, by decide⟩
            { creature := false, tapped, sick, haste := temporary.grants.haste } pool rfl
    · simpa only [ActivatedMana.basic, ActivatedMana.zeroCost, ActivatedMana.zeroPool, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 0 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 3 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), List.getElem?_eq_getElem (show 1 < (InteractionMana.amounts pool).length by simp [InteractionMana.amounts]), Option.getD_some] using
          ActivatedMana.prepare_basic ⟨1, by decide⟩
            { creature := false, tapped, sick, haste := temporary.grants.haste } pool rfl
  rcases p with ⟨id, card, token, tapped, sick, damage, plus_one_counters, temporary⟩
  cases token with
  | none => exact all ⟨card.val, hc⟩ id tapped sick damage plus_one_counters temporary
  | some definition => simp [activated.Permanent.basic_mana_payment, Permanent.intrinsic_ability, available]

@[step] theorem loop_catalog_refines (actor : Player) (pools : Array interaction.ManaPool 2#usize)
    (seat : Seat) (hb : seat.board.length ≤ 240)
    (hc : ∀ p ∈ seat.board.val, p.card.val < 60) :
    Game.mana_actions_loop actor pools seat (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = menu (TwoDeck.atPlayer pools (TwoDeck.player actor)) seat.board.val ⦄ := by
  let pool := TwoDeck.atPlayer pools (TwoDeck.player actor)
  unfold Game.mana_actions_loop
  apply loop.spec_decr_nat
    (fun x => seat.board.length - x.2.val)
    (fun x => x.2.val ≤ seat.board.length ∧
      x.1.val = menu pool (seat.board.val.take x.2.val))
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hlen : actions.length ≤ i.val := by
      change actions.val.length ≤ i.val
      rw [ha]
      exact (menu_bound _ _).trans (List.length_take_le _ _)
    unfold Game.mana_actions_loop.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < seat.board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hcard : p.card.val < 60 := hc p (by rw [hp]; exact List.getElem_mem _)
      have hindex : Player.index actor = .ok (OpeningTransition.actorIndex actor) := by
        cases actor <;> simp [Player.index, OpeningTransition.actorIndex,
          Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]
      rw [hindex]
      simp only [bind_ok]
      have hpool : Array.index_usize pools (OpeningTransition.actorIndex actor) = .ok pool := by
        cases actor <;> simp [Array.index_usize, pool, TwoDeck.atPlayer, TwoDeck.player, OpeningTransition.actorIndex]
      simp only [hpool, bind_ok]
      step with basic_source_payment p pool (by omega) as ⟨paid, hpaid⟩
      cases paid with
      | none =>
        have hnot : ¬available pool p := by simpa using hpaid.symm
        simp only [core.option.Option.is_some, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨increment, increment_post⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [increment_post, menu_step pool _ _ hidx, ← hp]
        simp [hnot, ha]
      | some payment =>
        have hav : available pool p := hpaid.mp rfl
        simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
        step as ⟨next, hn⟩
        step as ⟨increment, increment_post⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [increment_post, menu_step pool _ _ hidx, ← hp, if_pos hav, ← ha]
        exact hn
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = seat.board.length := by scalar_tac
      simpa [he] using ha
  · simp [menu]

/-- Actual runtime mana menus use only the deciding player's board and pool. -/
@[step] theorem game_catalog_refines (g : Game)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 240)
    (hc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
      p.card.val < 60) :
    Game.mana_actions g ⦃ r => r.val =
      menu (TwoDeck.atPlayer g.mana (TwoDeck.player g.actor))
        (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ⦄ := by
  unfold Game.mana_actions
  have hindex : Player.index g.actor = .ok (OpeningTransition.actorIndex g.actor) := by
    cases g.actor <;> simp [Player.index, OpeningTransition.actorIndex,
      Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]
  rw [hindex]
  simp only [bind_ok]
  have hseat : Array.index_usize g.seats (OpeningTransition.actorIndex g.actor) =
      .ok (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)) := by
    cases g.actor <;> simp [Array.index_usize, TwoDeck.atPlayer, TwoDeck.player,
      OpeningTransition.actorIndex]
  rw [hseat]
  simp only [bind_ok]
  exact loop_catalog_refines g.actor g.mana _ hb hc

#print axioms basic_source_payment
#print axioms game_catalog_refines
end
end SharedManaMenu
