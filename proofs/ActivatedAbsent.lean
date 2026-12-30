import InteractionTargetPool
import InteractionManaMenu

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAbsent
open OpeningTransition OpeningActions InteractionActivation

@[step] theorem loop_unchanged (g : Game) (actions : alloc.vec.Vec Action)
    (sorcery : Bool) (board : alloc.vec.Vec Permanent) (pool : interaction.ManaPool)
    (targets : alloc.vec.Vec Target) (bound : board.length < Usize.max)
    (cards : ∀ p ∈ board.val, p.card.val < 52)
    (absent : ∀ p ∈ board.val, ∀ ability, (Mana.facts p.card).ability ≠ .Activated ability) :
    activated.Game.add_activation_actions_loop0 g.seats g.active g.actor g.turn g.phase
      g.rng g.next_id g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat
      g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom
      g.outcome actions sorcery board pool targets 0#usize ⦃ r => r = actions ⦄ := by
  unfold activated.Game.add_activation_actions_loop0
  apply loop.spec_decr_nat
    (fun x => board.length - x.2.val)
    (fun x => x.2.val ≤ board.length ∧ x.1 = actions)
  · rintro ⟨cur, index⟩ ⟨hi, he⟩
    dsimp only at hi he
    subst cur
    unfold activated.Game.add_activation_actions_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len board
    · have hidx : index.val < board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨source, hs⟩
      have member : source ∈ board.val := by rw [hs]; exact List.getElem_mem _
      unfold Permanent.intrinsic_ability
      cases token : source.token with
      | some definition =>
        simp only [token, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, bind_ok]
        step as ⟨next, hn⟩
        scalar_tac
      | none =>
        simp only [token, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [Mana.catalog_facts_refines source.card (cards source member)]
        simp only [bind_ok]
        cases hab : (Mana.facts source.card).ability with
        | Activated ability => exact False.elim (absent source member ability hab)
        | Vanilla | Triggered _ | Spell _ | Damage _ _ | Keywords _ | BasicMana _ | GraveyardTrample _ | PreventDamage _ _ =>
          step as ⟨next, hn⟩
          scalar_tac
    · simp [hlt]
  · simp

theorem catalog_absent (card : cards.Card) (hc : card.val < 46) :
    ∀ ability, (Mana.facts card).ability ≠ .Activated ability := by
  have all : ∀ i : Fin 46, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability, facts.ability ≠ .Activated ability := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card (by omega))

@[step] theorem unchanged (g : Game) (actions : alloc.vec.Vec Action)
    (bounds : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 46) :
    activated.Game.add_activation_actions g actions ⦃ r => r = actions ⦄ := by
  have actorBound := actor_index_bound g.actor
  unfold activated.Game.add_activation_actions
  cases point : g.priority_point <;>
    simp only [point, core.option.Option.is_none, Option.isNone_none, Option.isNone_some,
      Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.is_empty, InteractionPriority.timing_refines,
      bind_ok, player_index_exact]
  all_goals
    step as ⟨seat, hs⟩
    step as ⟨pool, hp⟩
    step with InteractionTargetPool.game_catalog_refines g bounds
      (by intro i p hp; have h := cards i p hp; omega) as ⟨targets, ht⟩
    apply loop_unchanged
    · have h := bounds (actorFin g.actor)
      cases ha : g.actor <;> simp [hs, ha, actorIndex, actorFin] at h ⊢ <;> scalar_tac
    · intro p member
      have h := cards (actorFin g.actor) p
      cases ha : g.actor <;> simp [hs, ha, actorIndex, actorFin] at member h <;> exact Nat.lt_trans (h member) (by decide)
    · intro p member ability
      apply catalog_absent p.card
      have h := cards (actorFin g.actor) p
      cases ha : g.actor <;> simp [hs, ha, actorIndex, actorFin] at member h <;> exact h member

#print axioms unchanged
#print axioms loop_unchanged
end ActivatedAbsent
