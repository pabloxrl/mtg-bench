import Mana
import InteractionMana
import OpeningAPI

open Aeneas Aeneas.Std mtg_engine

namespace InteractionManaMenu
noncomputable section

/-- Mana color comes from the same immutable card definition as gameplay. -/
def kind (c : cards.Card) : Usize :=
  match (Mana.facts c).color with
  | .White => 0#usize
  | .Blue => 1#usize
  | .Red => 3#usize
  | .Green => 4#usize

@[simp] theorem kind_catalog_refines (c : cards.Card) (hc : c.val < 46) :
    mana_kind c = .ok (kind c) := by
  simp only [mana_kind, Mana.catalog_facts_refines c hc, bind_ok, kind]
  cases (Mana.facts c).color <;> rfl

@[simp] theorem kind_refines (c : cards.Card) (hc : c.val < 34) :
    mana_kind c = .ok (kind c) := kind_catalog_refines c (by omega)

/-- The menu offers only untapped lands whose pool counter has room. -/
def available (pool : interaction.ManaPool) (p : Permanent) : Prop :=
  (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37) ∧ p.tapped = false ∧
  (InteractionMana.amounts pool)[(kind p.card).val]! < 65535

instance (pool : interaction.ManaPool) (p : Permanent) : Decidable (available pool p) :=
  inferInstanceAs (Decidable ((_ ∨ _ ∨ _ ∨ _) ∧ _ ∧ _))

def menu (pool : interaction.ManaPool) (board : List Permanent) : List Action :=
  board.flatMap (fun p => if available pool p then [.ActivateMana p.id] else [])

theorem menu_bound (pool : interaction.ManaPool) (board : List Permanent) :
    (menu pool board).length ≤ board.length := by
  induction board with
  | nil => simp [menu]
  | cons p ps ih =>
    simp only [menu, List.flatMap_cons, List.length_append, List.length_cons] at *
    split_ifs <;> simp_all <;> omega

theorem menu_step (pool : interaction.ManaPool) (board : List Permanent)
    (i : Nat) (hi : i < board.length) :
    menu pool (board.take (i + 1)) = menu pool (board.take i) ++
      (if available pool board[i] then [.ActivateMana board[i].id] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [menu, Option.toList_some, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

@[step] theorem loop_catalog_refines (actor : Player) (pools : Array interaction.ManaPool 2#usize)
    (seat : Seat) (hb : seat.board.length ≤ 40)
    (hc : ∀ p ∈ seat.board.val, p.card.val < 46) :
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
      have hcard : p.card.val < 46 := hc p (by rw [hp]; exact List.getElem_mem _)
      rw [Mana.catalog_land_refines p.card hcard]
      simp only [bind_ok]
      by_cases land : p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37
      · simp only [land, decide_true, ↓reduceIte]
        by_cases tap : p.tapped = true
        · simp only [tap, ↓reduceIte]
          simp only [bind_ok]
          step
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [i2_post, menu_step pool _ _ hidx, ← hp, ← ha]
          simp [available, tap]
        · simp only [tap, Bool.false_eq_true, ↓reduceIte]
          have hindex : Player.index actor = .ok (OpeningTransition.actorIndex actor) := by
            cases actor <;> simp [Player.index, OpeningTransition.actorIndex,
              Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]
          rw [hindex]
          simp only [bind_ok]
          have hpool : Array.index_usize pools (OpeningTransition.actorIndex actor) = .ok pool := by
            cases actor <;> simp [Array.index_usize, pool, TwoDeck.atPlayer, TwoDeck.player, OpeningTransition.actorIndex]
          simp only [hpool, bind_ok]
          rw [kind_catalog_refines p.card hcard]
          simp only [bind_ok]
          step with InteractionMana.add_one_accepts_iff pool (kind p.card) as ⟨added, hadd⟩
          have hk : (kind p.card).val < 6 := by
            unfold kind; cases (Mana.facts p.card).color <;> decide +kernel
          simp only [hk, true_and] at hadd
          cases added with
          | none =>
            have hnot : ¬available pool p := by
              intro hav
              have h := hadd.mpr hav.2.2
              contradiction
            simp only [core.option.Option.is_some, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, bind_ok]
            step
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [i2_post, menu_step pool _ _ hidx, ← hp]
            simp [hnot, ha]
          | some nextPool =>
            have hav : available pool p := ⟨land, by simpa using tap, hadd.mp rfl⟩
            simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
            step as ⟨next, hn⟩
            step
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [i2_post, menu_step pool _ _ hidx, ← hp, if_pos hav, ← ha]
            exact hn
      · simp only [land, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, menu_step pool _ _ hidx, ← hp, ← ha]
        simp [available, land]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = seat.board.length := by scalar_tac
      simpa [he] using ha
  · simp [menu]

/-- Actual runtime mana menus use only the deciding player's board and pool. -/
@[step] theorem game_catalog_refines (g : Game)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
      p.card.val < 46) :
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

theorem menu_membership (pool : interaction.ManaPool) (board : List Permanent) (id : U8) :
    Action.ActivateMana id ∈ menu pool board ↔
      ∃ p ∈ board, p.id = id ∧ available pool p := by
  simp only [menu, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hm⟩
    split_ifs at hm with h
    · have he : id = p.id := by simpa using hm
      exact ⟨p, hp, he.symm, h⟩
    · simp at hm
  · rintro ⟨p, hp, he, hav⟩
    exact ⟨p, hp, by simp [hav, he]⟩

@[step] theorem mana_source_index (seats : Array Seat 2#usize) (actor : Usize)
    (ha : actor.val < 2) (id : U8)
    (hb : (seats.val[actor.val]'(by scalar_tac)).board.length ≤ 40)
    (hm : ∃ p ∈ (seats.val[actor.val]'(by scalar_tac)).board.val, p.id = id) :
    Game.apply_loop2 seats actor id 0#usize ⦃ r =>
      r.val < (seats.val[actor.val]'(by scalar_tac)).board.val.length ∧
      ((seats.val[actor.val]'(by scalar_tac)).board.val[r.val]?).map Permanent.id = some id ⦄ := by
  obtain ⟨p, hp, hid⟩ := hm
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hp
  unfold Game.apply_loop2
  apply loop.spec_decr_nat
    (fun i => (seats.val[actor.val]'(by scalar_tac)).board.val.length - i.val)
    (fun i => i.val ≤ n)
  · intro i hi
    unfold Game.apply_loop2.body
    step as ⟨seat, hs⟩
    have hidx : i.val < seat.board.val.length := by simp only [hs]; omega
    step as ⟨q, hq⟩
    by_cases h : q.id = id
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨by simpa [hs] using hidx, ?_⟩
      simp only [← hs, List.getElem?_eq_getElem hidx, Option.map_some]
      simpa [hq] using h
    · have hbool : (q.id != id) = true := by simpa using h
      simp only [hbool, ↓reduceIte]
      have hne : i.val ≠ n := by
        intro hi_eq
        apply h
        simpa [hq, hs, hi_eq, he] using hid
      step
      constructor <;> scalar_tac
  · simp

/-- A legal menu choice locates the same eligible permanent even if multiple
    cards share a definition. Object identifiers, not card names, select it. -/
@[step] theorem selected_source (seats : Array Seat 2#usize) (actor : Usize)
    (ha : actor.val < 2) (pool : interaction.ManaPool) (id : U8)
    (hb : (seats.val[actor.val]'(by scalar_tac)).board.length ≤ 40)
    (hu : ∀ p ∈ (seats.val[actor.val]'(by scalar_tac)).board.val,
      ∀ q ∈ (seats.val[actor.val]'(by scalar_tac)).board.val, p.id = q.id → p = q)
    (hm : Action.ActivateMana id ∈ menu pool (seats.val[actor.val]'(by scalar_tac)).board.val) :
    Game.apply_loop2 seats actor id 0#usize ⦃ r =>
      ∃ p, (seats.val[actor.val]'(by scalar_tac)).board.val[r.val]? = some p ∧
        p.id = id ∧ available pool p ⦄ := by
  obtain ⟨p, hp, hid, hav⟩ := (menu_membership _ _ _).mp hm
  apply WP.spec_mono (mana_source_index seats actor ha id hb ⟨p, hp, hid⟩)
  intro r hr
  let q := (seats.val[actor.val]'(by scalar_tac)).board.val[r.val]'hr.1
  have hq : q.id = id := by
    simpa [List.getElem?_eq_getElem hr.1, q] using hr.2
  have he : q = p := hu q (List.getElem_mem _) p hp (hq.trans hid.symm)
  refine ⟨p, ?_, hid, hav⟩
  simpa only [List.getElem?_eq_getElem hr.1] using congrArg some he

end
@[step] theorem loop_refines (actor : Player) (pools : Array interaction.ManaPool 2#usize)
    (seat : Seat) (hb : seat.board.length ≤ 40)
    (hc : ∀ p ∈ seat.board.val, p.card.val < 34) :
    Game.mana_actions_loop actor pools seat (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = menu (TwoDeck.atPlayer pools (TwoDeck.player actor)) seat.board.val ⦄ := by
  apply loop_catalog_refines actor pools seat hb
  intro p hp; have h := hc p hp; omega

@[step] theorem game_refines (g : Game)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 34) :
    Game.mana_actions g ⦃ r =>
      r.val = menu (TwoDeck.atPlayer g.mana (TwoDeck.player g.actor))
        (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ⦄ := by
  apply game_catalog_refines g hb
  intro p hp; have h := hc p hp; omega

#print axioms game_catalog_refines
end InteractionManaMenu
