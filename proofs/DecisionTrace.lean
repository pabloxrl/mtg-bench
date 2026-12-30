import Substeps

open Aeneas Aeneas.Std mtg_engine
namespace DecisionTrace

/-- Retain every successful real API call, including its deciding player. -/
inductive Execution : Game → List (Player × Action) → Game → Prop where
  | nil (g) : Execution g [] g
  | cons {g a middle xs last} : Game.apply g g.actor a = .ok (.Ok (),middle) →
      Execution middle xs last → Execution g ((g.actor,a)::xs) last

theorem replay {g xs last} (h : Execution g xs last) :
    InterfaceReplay.replay g xs = .ok last := by
  induction h with
  | nil => rfl
  | cons ha tail ih =>
    simp only [InterfaceReplay.replay,ha,bind_ok]
    exact ih

theorem witness {n g P} (h : CombatReach.Reach Game.apply n g P) :
    ∃ xs last, xs.length = n ∧ Execution g xs last ∧ P last := by
  induction n generalizing g with
  | zero => exact ⟨[],g,rfl,.nil g,h⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨⟨result,middle⟩,hr,hok,ht⟩ := InterfaceClone.returns ha
    obtain ⟨xs,last,hlen,hex,hp⟩ := ih ht
    dsimp only at hok
    rw [hok] at hr
    exact ⟨(g.actor,a)::xs,last,by simp [hlen],.cons hr hex,hp⟩

theorem bounded_witness {n g P} (h : CombatReach.Bounded Game.apply n g P) :
    ∃ xs last, xs.length ≤ n ∧ Execution g xs last ∧ P last := by
  induction n generalizing g with
  | zero => exact ⟨[],g,by simp,.nil g,h⟩
  | succ n ih =>
    rcases h with hp | ⟨a,ha⟩
    · exact ⟨[],g,by simp,.nil g,hp⟩
    · obtain ⟨⟨result,middle⟩,hr,hok,ht⟩ := InterfaceClone.returns ha
      obtain ⟨xs,last,hlen,hex,hp⟩ := ih ht
      dsimp only at hok
      rw [hok] at hr
      exact ⟨(g.actor,a)::xs,last,by simp only [List.length_cons]; omega,.cons hr hex,hp⟩

/-- A decision boundary exposes the same full authorized observation whether
its calls are replayed individually or delivered as a finite batch. Intermediate
observations remain visible in the API; this statement does not erase their data. -/
def Completes (g : Game) (n : Nat) (P : Game → Prop) : Prop :=
  ∃ xs last, xs.length ≤ n ∧ Execution g xs last ∧ P last ∧
    ∀ viewer, (do let final ← InterfaceReplay.replay g xs; Game.observe final viewer) =
      Game.observe last viewer ∧
      Game.observe last viewer ⦃ o => Composition.ObservationSpec last viewer o ⦄

theorem completion {decks n g P} (hg : InterfaceSafety.Domain decks g)
    (h : ∃ xs last, xs.length ≤ n ∧ Execution g xs last ∧ P last) : Completes g n P := by
  obtain ⟨xs,last,hlen,hex,hp⟩ := h
  have hr := replay hex
  have hd := InterfaceReplay.total hg xs
  rw [hr] at hd
  simp only [WP.spec_ok] at hd
  refine ⟨xs,last,hlen,hex,hp,?_⟩
  intro viewer
  exact ⟨by rw [hr]; simp only [bind_ok],Composition.observation_refines hd viewer⟩

/-- All complete attack, block and damage choices have bounded successful
runtime witnesses and exact boundary observations. The choice predicates are
independent combinatorial specifications from the combat stage. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      (∀ ids, ids.Nodup → CombatAttackComplete.EligibleIDs g ids →
        g.phase = .Attack → g.priority_point = none → g.outcome = none →
        Completes g (ids.length+1) (CombatAttackComplete.Declared g ids)) ∧
      (∀ choices, CombatBlockComplete.Legal g choices →
        g.phase = .Block → g.priority_point = none → g.outcome = none →
        Completes g (choices.length+1) (fun after => ∃ declared : Game,
          declared.phase = .Block ∧
          (CombatBlockComplete.pairs declared.combat.val).Perm
            (CombatBlockComplete.pairs g.combat.val ++ choices) ∧
          CombatFinish.Started declared after)) ∧
      (∀ target, CombatAllocationPlan.LegalPlan (OpeningRound.get decks) target →
        g.phase = .Block → g.priority_point = none → g.outcome = none →
        Completes g 411 (fun r => CombatAllocationPlan.Finished g target r ∧ r.phase = .Main2)) ⦄ := by
  apply WP.spec_mono (WP.spec_and (Composition.initialized_history seed decks legacy past)
    (WP.spec_and (ReachableDecisions.attacks seed decks legacy past)
      (WP.spec_and (ReachableDecisions.blocks seed decks legacy past)
        (ReachableDecisions.allocations seed decks legacy past))))
  rintro g ⟨⟨initial,hi,history,hg⟩,ha,hb,hd⟩
  refine ⟨?_,?_,?_⟩
  · intro ids hn he hp point ho
    obtain ⟨xs,last,hlen,hex,hp⟩ := witness (ha ids hn he hp point ho)
    exact completion hg ⟨xs,last,by omega,hex,hp⟩
  · intro choices hl hp point ho
    obtain ⟨xs,last,hlen,hex,hp⟩ := witness (hb choices hl hp point ho)
    exact completion hg ⟨xs,last,by omega,hex,hp⟩
  · intro target hl hp point ho
    exact completion hg (bounded_witness (hd target hl hp point ho))

end DecisionTrace
