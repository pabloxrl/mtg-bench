import ActivatedAbsent
import InteractionHandCastMenu
import InteractionTargetPool
import SpellMenuSafety

open Aeneas Aeneas.Std mtg_engine

set_option maxRecDepth 4096

namespace InteractionGameCastMenu
open InteractionActivation InteractionHandCastMenu OpeningTransition OpeningActions

def sorcery (g : Game) : Bool :=
  g.priority_point.isNone && InteractionPriority.same g.actor g.priority.holder &&
    InteractionPriority.same g.actor g.priority.active && decide (g.stack.val = []) &&
    InteractionPriority.main g.phase

@[step] theorem spell_actions_refines (g : Game) (actions : alloc.vec.Vec Action)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34)
    (hh : (seat g).hand.length ≤ 40)
    (hhand : ∀ c ∈ (seat g).hand.val, c.val < 37)
    (hcap : actions.length + 40 * 435584 < Usize.max)
    (hsafe : ∀ a ∈ actions.val, SpellActionFilter.Safe g a) :
    Game.add_spell_actions g actions ⦃ r =>
      r.length ≤ actions.length + (seat g).hand.length * 435584 ∧ ∀ action,
        action ∈ r.val ↔ action ∈ actions.val ∨
          HandAction (seat g).hand.val (pool g) (sorcery g)
            (InteractionTargetPool.targets g) (seat g).hand.length action ⦄ := by
  unfold Game.add_spell_actions
  have ht : (if core.option.Option.is_none g.priority_point then do
      let empty ← alloc.vec.Vec.is_empty g.stack
      interaction.PriorityWindow.sorcery_timing g.priority g.actor g.phase empty
    else Result.ok false) = .ok (sorcery g) := by
    simp only [alloc.vec.Vec.is_empty, bind_ok, InteractionPriority.timing_refines]
    cases hp : g.priority_point <;> simp [core.option.Option.is_none, sorcery, hp, Bool.and_assoc]
  dsimp only
  rw [ht]
  simp only [bind_ok]
  step with InteractionTargetPool.game_refines g hb hc as ⟨targets, htargets⟩
  rw [player_index_exact]
  simp only [bind_ok]
  have ha := actor_index_bound g.actor
  step as ⟨mp, hmp⟩
  have hpool : mp = pool g := by
    cases hact : g.actor <;> simpa [pool, actorIndex, TwoDeck.atPlayer, TwoDeck.player, hact] using hmp
  rw [hpool]
  step as ⟨s, hs⟩
  have hseat : s = seat g := hs
  rw [hseat]
  step with hand_casts_refines (alloc.vec.Vec.deref (seat g).hand) (pool g) (sorcery g) (alloc.vec.Vec.deref targets) actions (by simpa [alloc.vec.Vec.deref] using hh) (by intro c hm; have hc := hhand c (by simpa [alloc.vec.Vec.deref] using hm); omega)
    (by simpa [alloc.vec.Vec.deref, htargets] using InteractionTargetPool.targets_bound g hb) hcap as ⟨r, hr, hm⟩
  simp only [alloc.vec.Vec.deref,Slice.from_val,Slice.length,alloc.vec.Vec.length] at hr
  have safe : ∀ a ∈ r.val, SpellActionFilter.Safe g a := by
    intro a ha
    rcases (hm a).mp ha with original | generated
    · exact hsafe a original
    · apply SpellMenuSafety.hand g (pool g) (sorcery g) targets.val (seat g).hand.length a
      simpa only [alloc.vec.Vec.deref,Slice.from_val,Slice.length,alloc.vec.Vec.length] using generated
  step with SpellActionFilter.legacy_filter g (alloc.vec.Vec.deref r)
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val,Slice.length] using (show r.length < Usize.max by scalar_tac))
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using safe) hhand as ⟨filtered,hfiltered⟩
  simp only [alloc.vec.Vec.deref,Slice.from_val] at hfiltered
  constructor
  · have length := congrArg List.length hfiltered
    simpa only [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length, Slice.from_val,length] using hr
  · intro action
    rw [hfiltered]
    simpa only [alloc.vec.Vec.deref, Slice.from_val, Slice.length, alloc.vec.Vec.length, htargets] using hm action

/-- Priority windows expose only actor-owned mana and instant-cast choices,
    followed by the two explicit control actions. -/
@[step] theorem priority_actions_refines (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 34)
    (hh : (seat g).hand.length ≤ 40)
    (hhand : ∀ c ∈ (seat g).hand.val, c.val < 37) :
    Game.priority_actions g ⦃ r => r.length ≤ 17423402 ∧ ∀ action,
      action ∈ r.val ↔
        action ∈ InteractionManaMenu.menu (pool g)
          (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ∨
        HandAction (seat g).hand.val (pool g) (sorcery g)
          (InteractionTargetPool.targets g) (seat g).hand.length action ∨
        action = Action.Pass ∨ action = Action.Concede ⦄ := by
  unfold Game.priority_actions
  step with InteractionManaMenu.game_refines g ha hac as ⟨mana, hmana⟩
  have hmb : mana.length ≤ 40 := by
    change mana.val.length ≤ 40
    rw [hmana]
    exact (InteractionManaMenu.menu_bound _ _).trans ha
  step with spell_actions_refines g mana hb hc hh hhand (by scalar_tac)
    (fun a ha => SpellMenuSafety.mana g _ _ a (by simpa only [hmana] using ha))
    as ⟨casts, hbcasts, hmcasts⟩
  step with ActivatedAbsent.unchanged g casts hb
    (by intro i p hp; have h := hc i p hp; omega) as ⟨activated, hactivated⟩
  subst activated
  step as ⟨passed, hpassed⟩
  have hpbound : passed.length ≤ 17423401 := by
    simp only [alloc.vec.Vec.length, hpassed, List.length_append, List.length_cons, List.length_nil] at *
    omega
  step as ⟨result, hresult⟩
  constructor
  · simp only [alloc.vec.Vec.length, hresult, hpassed, List.length_append,
      List.length_cons, List.length_nil] at *
    omega
  · intro action
    simp only [hresult, hpassed, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, hmcasts, hmana]
    simp only [pool, or_assoc]

end InteractionGameCastMenu
