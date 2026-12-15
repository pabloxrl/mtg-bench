import Mana
import OpeningAPI

open Aeneas Aeneas.Std mtg_engine

namespace DeploymentMenus
open Mana OpeningActions

def choices (g : Game) (s : Seat) (i : Nat) : List Action :=
  match s.hand.val[i]? with
  | none => []
  | some c =>
    if c.val = 0 ∨ c.val = 7 ∨ c.val = 19 then
      if g.land_played then [] else [.PlayLand (index i)]
    else if (paymentSpec (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val c).isSome then
      [.Cast (index i)] else []

def menuPrefix (g : Game) (s : Seat) (n : Nat) : List Action :=
  (List.range n).flatMap (choices g s)

theorem choices_bound (g : Game) (s : Seat) (i : Nat) : (choices g s i).length ≤ 1 := by
  unfold choices
  split <;> try simp
  split_ifs <;> simp

theorem menuPrefix_bound (g : Game) (s : Seat) (n : Nat) : (menuPrefix g s n).length ≤ n := by
  induction n with
  | zero => simp [menuPrefix]
  | succ n ih =>
    have hb := choices_bound g s n
    simp only [menuPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append] at *
    omega

@[step] theorem menu_loop1 (g : Game) (seat : Seat)
    (hh : seat.hand.length ≤ 40) (hc : ∀ c ∈ seat.hand.val, c.val < 32)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40)
    (hbc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val, p.card.val < 32) :
    Game.legal_actions_loop1 g.seats g.active g.actor g.turn g.rng g.next_id
      g.land_played g.combat g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
      seat (alloc.vec.Vec.new Action) 0#usize ⦃ r => r.val = menuPrefix g seat seat.hand.length ⦄ := by
  unfold Game.legal_actions_loop1
  apply loop.spec_decr_nat
    (fun x => seat.hand.length - x.2.val)
    (fun x => x.2.val ≤ seat.hand.length ∧ x.1.val = menuPrefix g seat x.2.val)
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length ≤ i.val := by rw [show actions.length = actions.val.length from rfl, ha]; exact menuPrefix_bound _ _ _
    unfold Game.legal_actions_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len seat.hand
    · have hidx : i.val < seat.hand.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step
      have hcard : c.val < 32 := hc c (by rw [c_post]; exact List.getElem_mem _)
      rw [land_refines c hcard]
      simp only [bind_ok]
      split_ifs with hland hplayed
      all_goals try
        (step with payment_refines as ⟨pay, pay_post⟩
         have hsome := congrArg Option.isSome pay_post
         simp only [Option.isSome_map] at hsome
         simp only [core.option.Option.is_some, hsome]
         split_ifs)
      all_goals step
      all_goals try step
      all_goals
        simp_all [menuPrefix, List.range_succ, List.flatMap_append, choices]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = seat.hand.length := by scalar_tac
      simpa [hend] using ha
  · simp [menuPrefix]

@[step] theorem menu_loop5 (g : Game) (seat : Seat)
    (hh : seat.hand.length ≤ 40) (hc : ∀ c ∈ seat.hand.val, c.val < 32)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40)
    (hbc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val, p.card.val < 32) :
    Game.legal_actions_loop5 g.seats g.active g.actor g.turn g.rng g.next_id
      g.land_played g.combat g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
      seat (alloc.vec.Vec.new Action) 0#usize ⦃ r => r.val = menuPrefix g seat seat.hand.length ⦄ := by
  unfold Game.legal_actions_loop5
  apply loop.spec_decr_nat
    (fun x => seat.hand.length - x.2.val)
    (fun x => x.2.val ≤ seat.hand.length ∧ x.1.val = menuPrefix g seat x.2.val)
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length ≤ i.val := by rw [show actions.length = actions.val.length from rfl, ha]; exact menuPrefix_bound _ _ _
    unfold Game.legal_actions_loop5.body
    by_cases hlt : i < alloc.vec.Vec.len seat.hand
    · have hidx : i.val < seat.hand.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step
      have hcard : c.val < 32 := hc c (by rw [c_post]; exact List.getElem_mem _)
      rw [land_refines c hcard]
      simp only [bind_ok]
      split_ifs with hland hplayed
      all_goals try
        (step with payment_refines as ⟨pay, pay_post⟩
         have hsome := congrArg Option.isSome pay_post
         simp only [Option.isSome_map] at hsome
         simp only [core.option.Option.is_some, hsome]
         split_ifs)
      all_goals step
      all_goals try step
      all_goals
        simp_all [menuPrefix, List.range_succ, List.flatMap_append, choices]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = seat.hand.length := by scalar_tac
      simpa [hend] using ha
  · simp [menuPrefix]

def menu (g : Game) : List Action :=
  menuPrefix g (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor))
    (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ++ [.Pass, .Concede]

@[step] theorem main_menu (g : Game) (ho : g.outcome = none)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2)
    (hh : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 40)
    (hc : ∀ c ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.val, c.val < 32)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40)
    (hbc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val, p.card.val < 32) :
    Game.legal_actions g ⦃ r => r.val = menu g ⦄ := by
  unfold Game.legal_actions
  simp only [ho, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [Foundation.player_index_refines]
  cases ha : g.actor <;> rcases hp with hp | hp <;> simp only [bind_ok, hp]
  all_goals
    simp only [ha, TwoDeck.player, TwoDeck.atPlayer] at hh hc ⊢
    step as ⟨seat, hseat⟩
    have hloop1 := menu_loop1 g seat (by simpa [hseat] using hh) (by simpa [hseat] using hc) hb hbc
    have hloop5 := menu_loop5 g seat (by simpa [hseat] using hh) (by simpa [hseat] using hc) hb hbc
    simp only [ha, ho] at hloop1 hloop5
    first | step with hloop1 | step with hloop5
    have hbound := menuPrefix_bound g seat seat.hand.length
    step
    step
    all_goals first | scalar_tac | simp_all [menu, TwoDeck.atPlayer, TwoDeck.player, List.append_assoc]

theorem index_nat (n : Nat) (hn : n ≤ 40) : (index n).val = n := by
  have h := index_val (Usize.ofNat n (by scalar_tac))
  simpa using congrArg UScalar.val h

theorem play_mem (g : Game) (i : Usize)
    (hh : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 40) :
    Action.PlayLand i ∈ menu g ↔
      i.val < (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ∧
      (∃ c, (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.val[i.val]? = some c ∧
        (c.val = 0 ∨ c.val = 7 ∨ c.val = 19)) ∧ g.land_played = false := by
  simp only [menu, List.mem_append, List.mem_cons, List.not_mem_nil,
    Action.PlayLand.injEq, reduceCtorEq, or_false, menuPrefix, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, hm⟩
    unfold choices at hm
    split at hm
    · simp at hm
    · rename_i c he
      split_ifs at hm with hl hp
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Action.PlayLand.injEq, reduceCtorEq] at hm
      all_goals try contradiction
      have hij : i.val = j := by rw [hm, index_nat j (by omega)]
      exact ⟨by omega, ⟨c, by simpa [hij] using he, hl⟩, by simpa using hp⟩
  · rintro ⟨hi, ⟨c, he, hl⟩, hp⟩
    exact ⟨i.val, hi, by simp [choices, he, hl, hp]⟩

theorem cast_mem (g : Game) (i : Usize)
    (hh : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 40) :
    Action.Cast i ∈ menu g ↔
      i.val < (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ∧
      ∃ c, (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.val[i.val]? = some c ∧
        ¬(c.val = 0 ∨ c.val = 7 ∨ c.val = 19) ∧
        Payable (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val c := by
  simp only [menu, List.mem_append, List.mem_cons, List.not_mem_nil,
    reduceCtorEq, or_false, menuPrefix, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, hm⟩
    unfold choices at hm
    split at hm
    · simp at hm
    · rename_i c he
      split_ifs at hm with hl hp hpay
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Action.Cast.injEq, reduceCtorEq] at hm
      all_goals try contradiction
      have hij : i.val = j := by rw [hm, index_nat j (by omega)]
      exact ⟨by omega, c, by simpa [hij] using he, hl, (payment_iff _ _).mp (by assumption)⟩
  · rintro ⟨hi, c, he, hl, hp⟩
    have hs := (payment_iff _ _).mpr hp
    exact ⟨i.val, hi, by simp [choices, he, hl, hs]⟩

end DeploymentMenus
