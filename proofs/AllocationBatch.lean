import DecisionTrace
import AdvancedAllocationAudit

open Aeneas Aeneas.Std mtg_engine
namespace AllocationBatch
open AdvancedAllocationTargets AdvancedAllocationAudit AdvancedAllocationLegality AdvancedAllocationContext

/-- Allocation traces retain both blocker and player columns. -/
theorem menu_action_phase {g actions i j} (hm : InterfaceMenu.Menu g actions)
    (ha : action i j ∈ actions) : g.phase = .Damage := by
  cases j <;> simp only [action] at ha
  all_goals
    cases ho : g.outcome with
    | some o => simp [InterfaceMenu.Menu,ho] at hm; simp_all
    | none =>
      cases hp : g.phase with
      | Main1 | Main2 =>
        simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
        rw [hm] at ha
        simp only [DeploymentMenus.menu,DeploymentMenus.menuPrefix,List.mem_append,
          List.mem_cons,List.mem_singleton,reduceCtorEq,List.not_mem_nil,false_or,or_false,List.mem_flatMap] at ha
        obtain ⟨j,hj,hchoice⟩ := ha
        unfold DeploymentMenus.choices at hchoice
        split at hchoice
        · simp at hchoice
        · split_ifs at hchoice <;> simp_all
      | Mulligan =>
        simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
        rw [hm] at ha
        split at ha <;> simp_all
      | Bottom =>
        simp [InterfaceMenu.Menu,ho,hp,OpeningActions.bottoms] at hm
        rw [hm] at ha; simp at ha
      | Attack =>
        simp [InterfaceMenu.Menu,ho,hp,CombatAPI.attackMenu,CombatMenus.attacks] at hm
        rw [hm] at ha; simp at ha
      | Block =>
        simp [InterfaceMenu.Menu,ho,hp,CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices] at hm
        rw [hm] at ha
        simp only [List.mem_append,List.mem_cons,List.mem_singleton,reduceCtorEq,List.not_mem_nil,false_or,or_false,List.mem_flatMap] at ha
        obtain ⟨p,hp,hcast⟩ := ha
        unfold CombatMenus.blockChoices at hcast
        split_ifs at hcast <;> simp_all
      | Damage => rfl
      | Cleanup =>
        simp [InterfaceMenu.Menu,ho,hp,TurnMenus.discards] at hm
        rw [hm] at ha; simp at ha

theorem menu_assign_phase {g actions i j} (hm : InterfaceMenu.Menu g actions)
    (ha : Action.Assign i j ∈ actions) : g.phase = .Damage :=
  menu_action_phase (j := some j) hm ha

inductive Prefix : Game → List (U8 × Option U8) → Game → Prop where
  | nil (g) : Prefix g [] g
  | cons {g a b middle choices last} : Game.apply g g.actor (action a b) = .ok (.Ok (),middle) →
      Prefix middle choices last → Prefix g ((a,b)::choices) last

theorem stopped {decks g xs last} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Main2) (h : Prefix g xs last) : xs = [] ∧ last = g := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons g a b middle choices last hr tail =>
    have hs := Composition.step_refines hg g.actor (action a b)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    obtain ⟨_,_,actions,hm,ha⟩ := hs.1.1.mp rfl
    have he := menu_action_phase hm ha
    simp_all

/-- A batch reconstructs a legal matrix for each step that requested choices.
    An early step can lead to one new normal-step matrix after pruning. The
    shared Transition also retains any automatically resolved zero-allocation
    normal step, including its simultaneous damage and deaths. -/
inductive Resolved : Game → Game → Prop where
  | complete (target : Target) {before after : Game} : Fits before target →
      AdvancedAllocationTargets.Resolved before target after → after.phase = .Main2 → Resolved before after
  | next (target : Target) (middle : Game) {before after : Game} : Fits before target →
      AdvancedAllocationTargets.Resolved before target middle → before.first_damage_step = true →
      middle.phase = .Damage → middle.first_damage_step = false → middle.outcome = none →
      Resolved middle after → Resolved before after

theorem prepend {before mid after} (hs : snapshot mid = snapshot before)
    (hb : ∀ t, Fits mid t → Fits before t) (h : Resolved mid after) : Resolved before after := by
  have move {t r} (h : AdvancedAllocationTargets.Resolved mid t r) :
      AdvancedAllocationTargets.Resolved before t r := by
    obtain ⟨full,hfull,ht,hn,he⟩ := h
    exact ⟨full,hfull.trans hs,ht,hn,he⟩
  cases h with
  | complete t ht hr hp => exact .complete t (hb t ht) (move hr) hp
  | next t middle ht hr hf hp hn ho tail =>
    have he := AdvancedAllocationTargets.snapshot_first hs
    exact .next t middle (hb t ht) (move hr) (he ▸ hf) hp hn ho tail

theorem completed {before mid after}
    (hc : MatrixDomain mid) (hs : snapshot mid = snapshot before)
    (hb : ∀ t, Fits mid t → Fits before t) (hlegal : PlayerSafe mid)
    (hn : AdvancedPending.Next mid none) (he : AdvancedAdvance.Transition mid after)
    (hp : after.phase = .Main2) : Resolved before after := by
  obtain ⟨t,ht⟩ := hc.target
  have hf := AdvancedAllocationMatrix.target_legal hc.toDomain ht hn hlegal
  exact .complete t (hb t hf) ⟨mid,hs,ht,hn,he⟩ hp

theorem sound {decks g xs last} (hg : InterfaceSafety.Domain decks g)
    (hlegal : PlayerSafe g) (hp : g.phase = .Damage) (h : Prefix g xs last)
    (hlast : last.phase = .Main2) : Resolved g last := by
  induction h with
  | nil g => simp_all
  | @cons g a b middle choices last hr tail ih =>
    have hs := Composition.step_refines hg g.actor (action a b)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    obtain ⟨ho,_,actions,hm,ha⟩ := hs.1.1.mp rfl
    have hm' : CombatAssignMenu.Menu g actions := by
      simpa [InterfaceMenu.Menu,hp,ho] using hm
    obtain ⟨mid,hcontext,hsnap,hback,hsafe,hphase,hout,he⟩ :=
      AdvancedAllocationAudit.effect hg.state.toInv hp ho hlegal hm' ha (hs.1.2.2 rfl)
    have he' := he
    have complete (hn : AdvancedPending.Next mid none) (hpm : middle.phase = .Main2) : Resolved g last := by
      obtain ⟨_,rfl⟩ := stopped hs.2 hpm tail
      exact completed hcontext.matrix hsnap hback hsafe hn he' hpm
    cases he with
    | pending i hn =>
      exact prepend hsnap hback (ih hs.2 hsafe (hphase.trans hp) hlast)
    | normal first hn hf heffect => exact complete hn rfl
    | early_terminal first hn hf heffect ho' => exact complete hn rfl
    | early_normal first second final hn hf heffect ho' hprune hp' hl => exact complete hn rfl
    | early_pending first second i hn hf heffect ho' hprune hp' =>
      obtain ⟨t,ht⟩ := hcontext.matrix.target
      have hfit := AdvancedAllocationMatrix.target_legal hcontext.matrix.toDomain ht hn hsafe
      have hpf : middle.phase = .Damage := by
        rw [hprune.1]
        rw [AdvancedEffectFacts.frame heffect]
        exact hcontext.domain.phase
      have hfmiddle : middle.first_damage_step = false := by rw [hprune.1]; rfl
      have homiddle : middle.outcome = none := by rw [hprune.1]; exact ho'
      have hfirst := AdvancedAllocationTargets.snapshot_first hsnap
      exact .next t middle (hback t hfit) ⟨mid,hsnap,ht,hn,he'⟩ (hfirst ▸ hf) hpf hfmiddle homiddle
        (ih hs.2 (AdvancedAllocationLegality.advance hsafe he') hpf hlast)

/-- Reconstructed targets satisfy combined power and trample lethality. -/
theorem target_legal {g t} (hd : CombatPending.Domain g) (ht : Full g t)
    (hn : AdvancedPending.Next g none) (hs : PlayerSafe g) : Fits g t :=
  AdvancedAllocationMatrix.target_legal hd ht hn hs

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Damage → ∀ xs last, Prefix g xs last → last.phase = .Main2 →
        Resolved g last ⦄ := by
  apply WP.spec_mono (AdvancedAllocationLegality.initialized seed decks past)
  rintro g ⟨hg,hs⟩ hp xs last h hl
  exact sound hg hs hp h hl

end AllocationBatch
