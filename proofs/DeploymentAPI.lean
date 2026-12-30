import Deployment
import DeploymentMenus
import InteractionLand

open Aeneas Aeneas.Std mtg_engine

namespace DeploymentAPI
open Mana Deployment DeploymentMenus OpeningActions OpeningRound OpeningTransition

def seat (g : Game) : Seat := get g.seats (actorFin g.actor)

@[simp] theorem seat_at (g : Game) :
    TwoDeck.atPlayer g.seats (TwoDeck.player g.actor) = seat g := by
  cases h : g.actor <;> simp [seat, OpeningRound.get, actorFin, actorIndex, h, TwoDeck.atPlayer, TwoDeck.player]

@[simp] theorem activation_seat (g : Game) : InteractionActivation.seat g = seat g := by
  cases h : g.actor <;> simp [InteractionActivation.seat, seat, OpeningRound.get, actorFin, actorIndex, h]

structure Domain (g : Game) : Prop where
  phase : g.phase = .Main1 ∨ g.phase = .Main2
  point : g.priority_point = none
  outcome : g.outcome = none
  holder : g.priority.holder = g.actor
  hand_bound : (seat g).hand.length ≤ 40
  hand_cards : ∀ c ∈ (seat g).hand.val, c.val < 52
  board_bound : (seat g).board.length ≤ 40
  board_cards : ∀ p ∈ (seat g).board.val, p.card.val < 52
  boards : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40
  cards : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52
  stack_bound : g.stack.length ≤ 80
  unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
    ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q
  triggers_empty : g.triggers.pending.val = []

@[step] theorem domain_menu (g : Game) (h : Domain g) :
    Game.legal_actions g ⦃ r => r.val = menu g ⦄ := by
  apply main_menu g h.outcome h.triggers_empty h.phase h.point h.boards h.cards h.unique
  · simpa using h.board_bound
  · simpa using h.board_cards
  · simpa using h.hand_bound
  · simpa using h.hand_cards

theorem domain_membership (g : Game) (h : Domain g) :
    ∀ a, a ∈ menu g ↔ SpellMenuMembership.Member g a ∧ SpellActionFilter.legal g a = true := by
  apply DeploymentMenus.membership g h.outcome h.phase h.point h.boards h.cards h.unique
  · simpa using h.board_bound
  · simpa using h.board_cards
  · simpa using h.hand_bound
  · simpa using h.hand_cards

def entry (g : Game) (c : cards.Card) : Permanent :=
  { id := g.next_id, card := c, tapped := false, sick := true, damage := 0#u16, plus_one_counters := 0#u16, token := none, temporary := spells.Temporary.NONE }

/-- Immediate deployment is reserved for land plays; casting uses CastEffect. -/
def Effect (g : Game) (i : Usize) (land : Bool) (ids : List Nat) (g' : Game) : Prop :=
  land = true ∧ ids = [] ∧ ∃ hand board next,
    hand.val = (seat g).hand.val.eraseIdx i.val ∧
    board.val = (seat g).board.val ++ [entry g (seat g).hand.val[i.val]!] ∧
    next.val = g.next_id.val + 1 ∧
    g' = {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with hand, board},
      next_id := next, land_played := true, priority := {g.priority with passed := false}}

def CastEffect (g : Game) (i : Usize) (payment : interaction.ManaPool) (targets : Targets) (r : Game) : Prop :=
  ∃ (remaining : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell) (next : interaction.ManaPool),
    interaction.ManaPool.pay (InteractionActivation.pool g) (facts (seat g).hand.val[i.val]!).cost payment = .ok (some next) ∧
    remaining.val = (seat g).hand.val.eraseIdx i.val ∧
    stack.val = g.stack.val ++ [{ability := none, card := (seat g).hand.val[i.val]!, controller := g.actor, targets}] ∧
    r = {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with hand := remaining},
      mana := g.mana.set (actorIndex g.actor) next, stack, priority := {g.priority with passed := false}}

theorem play_land (g : Game) (h : Domain g) (i : Usize) (hid : g.next_id.val < 80)
    (hm : Action.PlayLand i ∈ menu g) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Effect g i true [] r.2 ⦄ := by
  obtain ⟨timing,card,lookup,land,unused⟩ :=
    (play_mem g i (by simpa using h.hand_bound) (domain_membership g h)).mp hm
  have hi := (List.getElem?_eq_some_iff.mp lookup).1
  obtain ⟨actions, actual, order⟩ := InteractionEffects.exact_result _ _ (domain_menu g h)
  apply WP.spec_mono (InteractionLand.plays g i actions h.outcome h.holder actual
    (by simpa [order] using hm) (by simpa using h.hand_bound) hi
    (by simpa using h.board_bound) (by omega))
  rintro ⟨result,r⟩ ⟨ok,hand,board,next,hh,hb,hn,frame⟩
  refine ⟨ok,rfl,rfl,hand,board,next,?_,?_,hn,?_⟩
  · simpa using hh
  · have hi' : i.val < (seat g).hand.val.length := by simpa using hi
    simpa [entry, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using hb
  · simpa using frame

theorem vector_capacity : 40 < Usize.max := by scalar_tac

theorem cast_creature (g : Game) (h : Domain g) (i : Usize) (payment : interaction.ManaPool)
    (hm : Action.CastPaid i payment ∈ menu g) :
    Game.apply g g.actor (.CastPaid i payment) ⦃ r => r.1 = .Ok () ∧ CastEffect g i payment .None r.2 ⦄ := by
  have selected := (cast_mem g i payment (domain_membership g h)).mp hm
  obtain ⟨hi,eligible,payable,nondamage⟩ := InteractionCastSelection.paid _ _ _ _ _ i payment selected
  obtain ⟨next,paid⟩ := InteractionCastSelection.payment _ payment _ payable
  have cost : (InteractionActivation.seat g).hand.val[i.val]! = (InteractionActivation.seat g).hand.val[i.val]'hi := by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  obtain ⟨actions,actual,order⟩ := InteractionEffects.exact_result _ _ (domain_menu g h)
  have card : ((InteractionActivation.seat g).hand.val[i.val]'hi).val < 52 := by
    apply h.hand_cards
    simpa using List.getElem_mem hi
  apply WP.spec_mono (InteractionCasting.creature_cast g i payment next actions h.outcome h.holder actual
    (by simpa [order] using hm) (by simpa using h.hand_bound) hi (by omega) h.stack_bound (by simpa only [cost] using paid))
  rintro ⟨result,r⟩ ⟨ok,hand,stack,hh,hs,frame⟩
  refine ⟨ok,hand,stack,next,?_,?_,?_,?_⟩
  · simpa using paid
  · simpa using hh
  · rw [← cost] at hs
    simpa using hs
  · simpa using frame

theorem cast_targeted (g : Game) (h : Domain g) (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (hm : Action.CastTargeted i payment targets ∈ menu g) :
    Game.apply g g.actor (.CastTargeted i payment targets) ⦃ r => r.1 = .Ok () ∧ CastEffect g i payment targets r.2 ⦄ := by
  have selected := (targeted_mem g i payment targets (domain_membership g h)).mp hm
  obtain ⟨hi,eligible,payable,two,announced⟩ := InteractionCastSelection.targeted _ _ _ _ _ i payment targets selected.1
  obtain ⟨next,paid⟩ := InteractionCastSelection.payment _ payment _ payable
  have cost : (InteractionActivation.seat g).hand.val[i.val]! = (InteractionActivation.seat g).hand.val[i.val]'hi := by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  obtain ⟨actions,actual,order⟩ := InteractionEffects.exact_result _ _ (domain_menu g h)
  have card : ((InteractionActivation.seat g).hand.val[i.val]'hi).val < 52 := by
    apply h.hand_cards
    simpa using List.getElem_mem hi
  apply WP.spec_mono (InteractionCasting.targeted_cast g i payment next targets actions h.outcome h.holder actual
    (by simpa [order] using hm) (by simpa using h.hand_bound) hi (by omega) h.stack_bound (by simpa only [cost] using paid))
  rintro ⟨result,r⟩ ⟨ok,hand,stack,hh,hs,frame⟩
  refine ⟨ok,hand,stack,next,?_,?_,?_,?_⟩
  · simpa using paid
  · simpa using hh
  · rw [← cost] at hs
    simpa using hs
  · simpa using frame

/-- Every rejected complete action retains pools, targets, stack and RNG. -/
theorem illegal_unchanged (g : Game) (h : Domain g) (a : Action) (ha : a ∉ menu g) :
    Game.apply g g.actor a ⦃ r => r.1 = .Err (.IllegalAction a g.phase) ∧ r.2 = g ⦄ := by
  obtain ⟨actions,actual,order⟩ := InteractionEffects.exact_result _ _ (domain_menu g h)
  rw [InteractionCasting.rejected_unchanged g a actions h.outcome actual (by simpa [order] using ha), WP.spec_ok]
  exact ⟨rfl,rfl⟩


theorem play_rejected (g : Game) (h : Domain g) (i : Usize)
    (hr : ¬(InteractionGameCastMenu.sorcery g = true ∧
      ∃ c, (seat g).hand.val[i.val]? = some c ∧ InteractionLandMenu.land c = true ∧ g.land_played = false)) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Err (.IllegalAction (.PlayLand i) g.phase) ∧ r.2 = g ⦄ := by
  apply illegal_unchanged g h
  intro member
  exact hr (by simpa using (play_mem g i (by simpa using h.hand_bound) (domain_membership g h)).mp member)

theorem cast_rejected (g : Game) (h : Domain g) (i : Usize) (payment : interaction.ManaPool)
    (hr : ¬(i.val < (seat g).hand.length ∧
      InteractionCastTiming.eligible (seat g).hand.val[i.val]! (InteractionGameCastMenu.sorcery g) = true ∧
      InteractionMana.Payable (facts (seat g).hand.val[i.val]!).cost (InteractionActivation.pool g) payment ∧
      ∀ a b, (facts (seat g).hand.val[i.val]!).ability ≠ .Damage a b)) :
    Game.apply g g.actor (.CastPaid i payment) ⦃ r => r.1 = .Err (.IllegalAction (.CastPaid i payment) g.phase) ∧ r.2 = g ⦄ := by
  apply illegal_unchanged g h
  intro member
  have selected := (cast_mem g i payment (domain_membership g h)).mp member
  exact hr (by simpa using InteractionCastSelection.paid _ _ _ _ _ i payment selected)

theorem invalid_index (g : Game) (h : Domain g) (i : Usize)
    (payment : interaction.ManaPool) (targets : Targets) (hi : (seat g).hand.length ≤ i.val) :
    (Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Err (.IllegalAction (.PlayLand i) g.phase) ∧ r.2 = g ⦄) ∧
    (Game.apply g g.actor (.CastPaid i payment) ⦃ r => r.1 = .Err (.IllegalAction (.CastPaid i payment) g.phase) ∧ r.2 = g ⦄) ∧
    (Game.apply g g.actor (.CastTargeted i payment targets) ⦃ r => r.1 = .Err (.IllegalAction (.CastTargeted i payment targets) g.phase) ∧ r.2 = g ⦄) := by
  refine ⟨play_rejected g h i ?_, cast_rejected g h i payment (by omega), ?_⟩
  · rintro ⟨_,c,lookup,_⟩
    have bound := (List.getElem?_eq_some_iff.mp lookup).1
    change (seat g).hand.val.length ≤ i.val at hi
    omega
  · apply illegal_unchanged g h
    intro member
    have selected := (targeted_mem g i payment targets (domain_membership g h)).mp member
    have bound := (InteractionCastSelection.targeted _ _ _ _ _ i payment targets selected.1).1
    simp only [activation_seat] at bound
    change (seat g).hand.val.length ≤ i.val at hi
    omega

theorem insufficient_mana (g : Game) (h : Domain g) (i : Usize) (c : cards.Card)
    (payment : interaction.ManaPool) (hc : (seat g).hand.val[i.val]? = some c)
    (hm : ¬InteractionMana.Payable (facts c).cost (InteractionActivation.pool g) payment) :
    Game.apply g g.actor (.CastPaid i payment) ⦃ r => r.1 = .Err (.IllegalAction (.CastPaid i payment) g.phase) ∧ r.2 = g ⦄ := by
  apply cast_rejected g h i payment
  rintro ⟨_,_,payable,_⟩
  apply hm
  simpa only [List.getElem!_eq_getElem?_getD, hc, Option.getD_some] using payable

end DeploymentAPI
