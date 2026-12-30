import SharedTargets
import InteractionResolver

open Aeneas Aeneas.Std mtg_engine
namespace SharedActionFilter
open InteractionActivation OpeningTransition

@[simp] theorem clone_action (a : Action) : Action.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> simp [Action.Insts.CoreCloneClone.clone,
    interaction.ManaPool.Insts.CoreCloneClone.clone,Targets.Insts.CoreCloneClone.clone,lift]

def Safe (g : Game) : Action → Prop
  | .CastTargeted hand _ _ => hand.val < (seat g).hand.length
  | _ => True

noncomputable def legal (g : Game) : Action → Bool
  | .CastTargeted hand _ targets =>
      ((seat g).hand.val[hand.val]?).any (fun c => match (Mana.facts c).ability with
        | .Spell program => SpellTargets.choicesLegal g program.targets targets
        | _ => true)
  | _ => true

/-- The extra filter checks the selected card's typed program against its
    current targets, without changing payment, order, or game state. -/
@[step] theorem action (g : Game) (a : Action) (hs : Safe g a)
    (hc : ∀ c ∈ (seat g).hand.val, c.val < 60) (ht : SharedTargets.Ready g) :
    Game.program_action_legal g a ⦃ r => r = legal g a ⦄ := by
  cases a <;> try simp [Game.program_action_legal,legal]
  case CastTargeted hand payment targets =>
    rw [player_index_exact]
    simp only [bind_ok]
    have hi := actor_index_bound g.actor
    step as ⟨s,hseat⟩
    have he : s = seat g := hseat
    rw [he]
    have index : hand.val < (seat g).hand.val.length := hs
    step as ⟨c,hcard⟩
    have bound : c.val < 60 := hc c (by rw [hcard]; exact List.getElem_mem _)
    rw [Mana.expanded_facts_refines c bound]
    simp only [bind_ok]
    cases hab : (Mana.facts c).ability <;>
      simp only [legal,List.getElem?_eq_getElem index,Option.any_some,← hcard,hab]
    all_goals try (solve | simp only [WP.spec_ok])
    exact SharedTargets.choices_refines g _ targets ht

/-- Legacy target spells need no typed-program target lookup, but their hand
    index is still checked before the extra filter can read the definition. -/
theorem legacy_action (g : Game) (a : Action) (hs : Safe g a)
    (hc : ∀ c ∈ (seat g).hand.val, c.val < 37) :
    Game.program_action_legal g a = .ok true := by
  cases a <;> try rfl
  case CastTargeted hand payment targets =>
    have proof : Game.program_action_legal g (.CastTargeted hand payment targets) ⦃ r => r = true ⦄ := by
      unfold Game.program_action_legal
      rw [player_index_exact]
      simp only [bind_ok]
      have hi := actor_index_bound g.actor
      step as ⟨s,hseat⟩
      have he : s = seat g := hseat
      rw [he]
      have index : hand.val < (seat g).hand.val.length := hs
      step as ⟨c,hcard⟩
      have bound : c.val < 37 := hc c (by rw [hcard]; exact List.getElem_mem _)
      rw [Mana.expanded_facts_refines c (by omega)]
      simp only [bind_ok]
      cases hab : (Mana.facts c).ability <;> try simp
      case Spell program => exact False.elim (InteractionResolver.legacy_not_program c bound program hab)
    obtain ⟨r,hr,rfl⟩ := InteractionEffects.exact_result _ _ proof
    exact hr

theorem filter_step (actions : List Action) (accept : Action → Bool) (n : Nat)
    (hn : n < actions.length) :
    (actions.take (n+1)).filter accept = (actions.take n).filter accept ++
      (if accept actions[n] then [actions[n]] else []) := by
  exact AdvancedDeaths.filter_take_succ actions accept n hn

/-- The genuine filtering loop retains exactly accepted actions in order. -/
@[step] theorem filter (g : Game) (actions : Slice Action) (accept : Action → Bool)
    (bound : actions.length < Usize.max)
    (check : ∀ a ∈ actions.val, Game.program_action_legal g a = .ok (accept a)) :
    Game.filter_spell_actions g actions ⦃ r => r.val = actions.val.filter accept ⦄ := by
  unfold Game.filter_spell_actions Game.filter_spell_actions_loop
  apply loop.spec_decr_nat
    (fun x => actions.length - x.2.val)
    (fun x => x.2.val ≤ actions.length ∧ x.1.val = (actions.val.take x.2.val).filter accept)
  · rintro ⟨current,n⟩ ⟨hn,he⟩
    dsimp only at hn he
    have cap : current.length ≤ n.val := by
      change current.val.length ≤ n.val
      rw [he]
      exact le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
    unfold Game.filter_spell_actions_loop.body
    by_cases hlt : n < Slice.len actions
    · have hidx : n.val < actions.val.length := by scalar_tac
      simp only [hlt,↓reduceIte]
      step as ⟨a,ha⟩
      rw [clone_action]
      simp only [bind_ok]
      rw [clone_action]
      simp only [bind_ok]
      rw [check a (by rw [ha]; exact List.getElem_mem _)]
      simp only [bind_ok]
      cases hac : accept a
      · simp only [Bool.false_eq_true,↓reduceIte,bind_ok]
        step as ⟨next,hnext⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hnext,filter_step _ _ _ hidx,← ha,hac]
        simpa using he
      · simp only [↓reduceIte]
        step as ⟨filtered,hfiltered⟩
        step as ⟨next,hnext⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hnext,filter_step _ _ _ hidx,← ha,hac]
        simpa [he] using hfiltered
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have endIndex : n.val = actions.length := by scalar_tac
      simpa [endIndex] using he
  · simp

/-- Full filtering contract from typed structural preconditions. -/
@[step] theorem filters (g : Game) (actions : Slice Action)
    (bound : actions.length < Usize.max)
    (safe : ∀ a ∈ actions.val, Safe g a)
    (cards : ∀ c ∈ (seat g).hand.val, c.val < 60) (targets : SharedTargets.Ready g) :
    Game.filter_spell_actions g actions ⦃ r => r.val = actions.val.filter (legal g) ⦄ := by
  apply filter g actions (legal g) bound
  intro a ha
  obtain ⟨b,hb,he⟩ := InteractionEffects.exact_result _ _ (action g a (safe a ha) cards targets)
  simpa only [he] using hb

/-- The extra typed-program filter preserves all valid legacy menu actions. -/
@[step] theorem legacy_filter (g : Game) (actions : Slice Action)
    (bound : actions.length < Usize.max)
    (safe : ∀ a ∈ actions.val, Safe g a)
    (cards : ∀ c ∈ (seat g).hand.val, c.val < 37) :
    Game.filter_spell_actions g actions ⦃ r => r.val = actions.val ⦄ := by
  apply WP.spec_mono (filter g actions (fun _ => true) bound (fun a ha => legacy_action g a (safe a ha) cards))
  intro r hr
  simpa using hr

#print axioms filters
#print axioms legacy_filter
#print axioms action
#print axioms legacy_action
#print axioms filter
end SharedActionFilter
