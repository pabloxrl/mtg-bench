import InteractionResumeCombat
import CombatReach

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResumeCombatReach
open InteractionResumeCombat CombatReach

/-- The selected no-response policy consists of two exported pass actions.
    Normal damage runs only after the second pass has emptied both mana pools. -/
theorem resume {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actor : g.actor = g.active) (holder : g.priority.holder = g.active)
    (passed : g.priority.passed = false) (normal : g.first_damage_step = false)
    (empty : g.stack.val = []) (live : g.outcome = none) :
    Reach Game.apply 2 g (fun r => DeploymentInvariant.Inv decks r ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
        AdvancedAdvance.Transition (closed {g with mana := Array.repeat 2#usize pool}) r) := by
  have stage : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup := by simp [phase]
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have protocol : g.priority = ⟨g.active,g.active,false⟩ := by
    have active := InteractionEndCombat.active h
    cases eq : g.priority
    simp_all
  refine ⟨.Pass,WP.spec_mono (InteractionWaitInvariant.passes_state h stage priority live passed) ?_⟩
  rintro ⟨result,r⟩ ⟨ok,hw,rfl⟩
  let waited := {g with
    actor := InteractionPriority.other g.actor,
    priority := {g.priority with holder := InteractionPriority.other g.actor, passed := true}}
  have hw' : DeploymentInvariant.Inv decks waited := hw
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total hw')
  have waitingPriority : InteractionInvariant.HasPriority waited := priority
  refine ⟨ok,.Pass,?_⟩
  apply InteractionPass.advances waited actions (fun r => DeploymentInvariant.Inv decks r ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
        AdvancedAdvance.Transition (closed {g with mana := Array.repeat 2#usize pool}) r)
    live menu (InteractionWaitInvariant.pass_member waited live waitingPriority actions.val members)
    rfl rfl (by simp [waited,alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.1.triggers_empty)
  intro pool zero
  have base : DeploymentInvariant.Inv decks {g with mana := Array.repeat 2#usize pool} :=
    ⟨h.valid,h.budget,h.clock,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩
  have actual := advance base phase point actor holder passed normal empty live
  have checked : Game.advance_damage (closed {g with mana := Array.repeat 2#usize pool})
      ⦃ r => DeploymentInvariant.Inv decks r ∧
        ∃ next, InteractionMana.amounts next = List.replicate 6 0 ∧
          AdvancedAdvance.Transition (closed {g with mana := Array.repeat 2#usize next}) r ⦄ :=
    WP.spec_mono actual (fun r hr => ⟨hr.1,pool,zero,hr.2⟩)
  simpa [waited,Game.advance_priority_window,point,closed,actor,protocol] using checked

end InteractionResumeCombatReach
