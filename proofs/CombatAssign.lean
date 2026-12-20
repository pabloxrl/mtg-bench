import CombatFinish
import AdvancedAssignBlocker
import AdvancedAssignPlayer

open Aeneas Aeneas.Std mtg_engine
namespace CombatAssign
open CombatAllocation AdvancedAllocationDomain

/-- Exact point update followed by the shared damage-step relation. The total
    includes player allocation and the source must participate in this step. -/
def Effect (g : Game) (attacker blocker : U8) (r : Game) : Prop :=
  ∃ (i k : Usize) (c : Combat) (v : U16),
    g.combat.val[i.val]? = some c ∧ c.attacker = attacker ∧
    c.blockers.val[k.val]? = some blocker ∧ k.val < c.assigned.val.length ∧
    v.val = c.assigned.val[k.val]!.val + 1 ∧ CombatPending.Pending g c ∧
    CombatFinish.Advance (allocate g i c (c.assigned.set k v) c.assigned_player) r

@[step] theorem assign {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (attacker blocker : U8)
    (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Effect g attacker blocker r.2 ⦄ := by
  apply WP.spec_mono (AdvancedAssignBlocker.assign h hp point holder ho attacker blocker actions hm ha)
  rintro ⟨result,r⟩ ⟨hok,_,i,k,c,v,hic,hatt,hkb,hka,hv,he⟩
  refine ⟨hok,i,k,c,v,hic,hatt,hkb,hka,hv,?_,he⟩
  rcases hm with ⟨_,rfl⟩ | ⟨j,d,hn,hjd,rfl⟩
  · simp at ha
  · have hm := (CombatAssignMenu.assign_mem g d attacker blocker).mp ha
    have hcd := CombatIncrement.combat_unique h c (List.mem_of_getElem? hic)
      d (List.mem_of_getElem? hjd) (hatt.trans hm.1.symm)
    obtain ⟨_,e,hje,hpending,_⟩ := hn
    have hde : d = e := Option.some.inj (hjd.symm.trans hje)
    simpa [hcd,hde] using hpending

end CombatAssign
