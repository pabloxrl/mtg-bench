import SharedActivatedPerSource
import SharedTargetPool
import InteractionManaMenu
import SharedActivationPrograms

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivatedOuter
open OpeningTransition OpeningActions InteractionActivation

noncomputable def sourceActions (g : Game) (pool : interaction.ManaPool)
    (targets : List Target) (source : Permanent) : List Action :=
  if source.token.isSome then [] else match (Mana.facts source.card).ability with
  | .Activated ability => SharedActivatedPerSource.menu g source ability pool targets
  | _ => []

@[step] theorem loop_refines (g : Game) (actions : alloc.vec.Vec Action)
    (sorcery : Bool) (board : alloc.vec.Vec Permanent) (pool : interaction.ManaPool)
    (targets : alloc.vec.Vec Target) (bound : board.length < Usize.max)
    (cards : ∀ p ∈ board.val, p.card.val < 60)
    (ready : SharedTargets.Ready g) (targetBound : targets.length ≤ 482)
    (capacity : actions.length + board.length * 2000000 < Usize.max) :
    activated.Game.add_activation_actions_loop0 g.seats g.active g.actor g.turn g.phase
      g.rng g.next_id g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat
      g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom
      g.outcome actions sorcery board pool targets 0#usize ⦃ r => r.length ≤ actions.length + board.length * 2000000 ∧
        r.val = actions.val ++ board.val.flatMap (sourceActions g pool targets.val) ⦄ := by
  unfold activated.Game.add_activation_actions_loop0
  apply loop.spec_decr_nat
    (fun x => board.length - x.2.val)
    (fun x => x.2.val ≤ board.length ∧
      x.1.length ≤ actions.length + x.2.val * 2000000 ∧
      x.1.val = actions.val ++ (board.val.take x.2.val).flatMap (sourceActions g pool targets.val))
  · rintro ⟨cur, index⟩ ⟨hi, hsize, he⟩
    dsimp only at hi he
    unfold activated.Game.add_activation_actions_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len board
    · have hidx : index.val < board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨source, hs⟩
      have member : source ∈ board.val := by rw [hs]; exact List.getElem_mem _
      cases token : source.token with
      | none =>
        simp only [Permanent.intrinsic_ability,token,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
        rw [Mana.expanded_facts_refines source.card (cards source member)]
        simp only [bind_ok]
        cases hab : (Mana.facts source.card).ability with
        | Activated ability =>
          have registered := SharedActivationPrograms.legacy_handle source.card (cards source member) ability hab
          have timing := ActivatedRegistry.priority_timing source.card registered ability hab
          have timingEq : activated.Timing.Insts.CoreCmpPartialEqTiming.eq ability.timing .Priority = .ok true := by simp [activated.Timing.Insts.CoreCmpPartialEqTiming.eq, timing]
          simp only [timingEq]
          simp only [bind_ok, ↓reduceIte]
          rw [← Std.bind_assoc]
          change (do let nextActions ← SharedActivatedPerSource.sourceMenu g source ability pool targets cur; _) ⦃ r => _ ⦄
          step with SharedActivatedPerSource.refines g source ability pool targets cur
            registered hab ready targetBound (by scalar_tac) as ⟨nextActions, hnsize, hnval⟩
          step as ⟨next, hn⟩
          refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
          rw [hnval, he]
          simp only [hn]
          rw [List.take_add_one, List.getElem?_eq_getElem hidx]
          simp only [List.flatMap_append, Option.toList_some, List.flatMap_cons, List.flatMap_nil]
          rw [← hs]
          simp [sourceActions, token, hab, List.append_assoc]
        | Vanilla | PreventDamage _ _ | Triggered _ | Spell _ | Damage _ _ | Keywords _ | BasicMana _ | GraveyardTrample _ =>
          step as ⟨next, hn⟩
          refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
          rw [he]
          simp only [hn]
          rw [List.take_add_one, List.getElem?_eq_getElem hidx]
          simp only [List.flatMap_append, Option.toList_some, List.flatMap_cons, List.flatMap_nil]
          rw [← hs]
          simp [sourceActions, token, hab]
      | some definition =>
        simp only [Permanent.intrinsic_ability,token,core.option.Option.is_some,Option.isSome_some,↓reduceIte,bind_ok]
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac,by scalar_tac,?_,by scalar_tac⟩
        rw [he]
        simp only [hn]
        rw [List.take_add_one,List.getElem?_eq_getElem hidx]
        simp only [List.flatMap_append,Option.toList_some,List.flatMap_cons,List.flatMap_nil]
        rw [← hs]
        simp [sourceActions,token]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have done : index.val = board.length := by scalar_tac
      exact ⟨by scalar_tac, by simpa [done] using he⟩
  · simp

@[step] theorem game_refines (g : Game) (actions : alloc.vec.Vec Action)
    (bounds : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (ready : SharedTargets.Ready g)
    (capacity : actions.length + 480000000 < Usize.max) :
    activated.Game.add_activation_actions g actions ⦃ r => r.length ≤ actions.length + 480000000 ∧
      r.val = actions.val ++ (seat g).board.val.flatMap (sourceActions g (pool g) (InteractionTargetPool.targets g)) ⦄ := by
  have actorBound := actor_index_bound g.actor
  unfold activated.Game.add_activation_actions
  cases point : g.priority_point <;>
    simp only [point, core.option.Option.is_none, Option.isNone_none, Option.isNone_some,
      Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.is_empty, InteractionPriority.timing_refines,
      bind_ok, player_index_exact]
  all_goals
    step as ⟨seat, hs⟩
    step as ⟨pool, hp⟩
    step with SharedTargetPool.game_catalog_refines g bounds
      (by intro i p hp; have h := cards i p hp; omega) as ⟨targets, ht⟩
    have sb : seat.board.length ≤ 240 := by
      have h := bounds (actorFin g.actor)
      cases ha : g.actor <;> simpa [hs, ha, actorIndex, actorFin] using h
    have sc : ∀ p ∈ seat.board.val, p.card.val < 60 := by
      intro p member
      have h := cards (actorFin g.actor) p
      cases ha : g.actor <;> simp [hs, ha, actorIndex, actorFin] at member h <;> exact h member
    rw [← point]
    step with loop_refines g actions _ seat.board pool targets (by scalar_tac) sc ready
      (by change targets.val.length ≤ 482; rw [ht]; exact SharedTargetPool.targets_bound g bounds)
      (by scalar_tac) as ⟨result, hr, hv⟩
    refine ⟨by scalar_tac, ?_⟩
    cases actor : g.actor <;> simpa [hs,hp,ht,InteractionActivation.pool,InteractionActivation.seat,actor,actorIndex,TwoDeck.atPlayer,TwoDeck.player] using hv

#print axioms game_refines
#print axioms loop_refines
end SharedActivatedOuter

