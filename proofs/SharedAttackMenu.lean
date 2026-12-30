import CombatMenus
import SharedAttackEligibility

open Aeneas Aeneas.Std mtg_engine
namespace SharedAttackMenu
open Mana CombatMenus

@[step] theorem attack_loop (g : Game) (seat : Seat) (hcombat : g.combat.length ≤ 240)
    (hb : seat.board.length ≤ 240)
    (hc : ∀ p ∈ seat.board.val, p.card.val < 60) :
    Game.decision_actions_loop4 g.seats g.active g.actor g.turn g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome seat (alloc.vec.Vec.new Action) 0#usize
      ⦃ r => r.val = attacks g.combat.val seat.board.val ⦄ := by
  unfold Game.decision_actions_loop4
  apply loop.spec_decr_nat
    (fun x => seat.board.length - x.2.val)
    (fun x => x.2.val ≤ seat.board.length ∧
      x.1.val = attacks g.combat.val (seat.board.val.take x.2.val))
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length ≤ i.val := by
      rw [show actions.length = actions.val.length from rfl, ha]
      simp only [attacks, List.length_map]
      exact le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
    unfold Game.decision_actions_loop4.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < seat.board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hcard : p.card.val < 60 := hc p (by rw [hp]; exact List.getElem_mem _)
      rw [expanded_permanent_land_refines p (by omega)]
      simp only [bind_ok]
      split_ifs with hland htapped
      all_goals try (rw [PermanentKeywords.expanded_refines p hcard, bind_ok, Keywords.control_refines]; simp only [Keywords.characteristics, bind_ok]; split_ifs)
      all_goals try (step with SharedAttackEligibility.used as ⟨used, hu⟩; simp only [hu]; split_ifs)
      all_goals step
      all_goals try step
      all_goals
        simp_all [attacks_take_succ, eligible, Keywords.characteristics]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = seat.board.length := by scalar_tac
      simpa [hend, attacks] using ha
  · simp [attacks]

@[step] theorem attack_menu (g : Game) (ho : g.outcome = none)
    (empty : g.triggers.pending.val = [])
    (hp : g.phase = .Attack) (point : g.priority_point = none) (hcombat : g.combat.length ≤ 240)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 240)
    (hc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
      p.card.val < 60) :
    Game.legal_actions g ⦃ r =>
      r.val = attacks g.combat.val (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++
        [.FinishAttacks, .Concede] ⦄ := by
  unfold Game.legal_actions
  simp only [ho, point, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TriggerPlacement.empty_actor_eq _ empty, bind_ok]
  unfold Game.decision_actions
  rw [Foundation.player_index_refines]
  cases ha : g.actor <;> simp only [bind_ok, hp]
  all_goals
    simp only [ha, TwoDeck.player, TwoDeck.atPlayer] at hb hc ⊢
    step as ⟨seat, hseat⟩
    have hloop := attack_loop g seat hcombat (by simpa [hseat] using hb) (by simpa [hseat] using hc)
    simp only [ha] at hloop
    step with hloop
    have hlen : (attacks g.combat.val seat.board.val).length ≤ 240 :=
      le_trans (by simp [attacks]; exact List.length_filter_le _ _) (by simpa [hseat] using hb)
    step
    step
    all_goals first | scalar_tac | (simp_all [List.append_assoc]; try rfl)


#print axioms attack_loop
#print axioms attack_menu
end SharedAttackMenu
