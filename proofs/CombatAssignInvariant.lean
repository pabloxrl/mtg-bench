import CombatFinishInvariant
import AdvancedAssignBlocker
import AdvancedAssignPlayer
import CombatAssignState

open Aeneas Aeneas.Std mtg_engine

namespace CombatInvariant
open CombatSnapshot CombatAllocation

theorem damage_actor {decks g} (h : Inv decks g) (hp : g.phase = .Damage) (point : g.priority_point = none) : g.actor = g.active := by
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h14,_,_,_,_,_,_,_⟩
  have he := (h14 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
    (by simp [TwoDeck.abstract,TwoDeck.phase,hp])).2
  have hn : TwoDeck.player g.actor = TwoDeck.player g.active := by
    simpa [TwoDeck.abstract,TwoDeck.phase,hp,point] using he
  cases ha : g.actor <;> cases hb : g.active <;> simp_all [TwoDeck.player]

theorem abstract_assign (g : Game) (i : Usize) (c : Combat) (assigned : alloc.vec.Vec U16) :
    TwoDeck.abstract {g with combat := g.combat.set i {c with assigned}} =
      CombatState.assign (TwoDeck.abstract g) i.val (TwoDeck.combat c) (assigned.val.map UScalar.val) := by
  simp [TwoDeck.abstract,CombatState.assign,alloc.vec.Vec.set_val_eq,List.map_set,TwoDeck.combat]

@[step] theorem assign_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (attacker blocker : U8)
    (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (AdvancedAssignBlocker.assign h hp point holder ho attacker blocker actions hm ha)
  rintro ⟨result,r⟩ ⟨hok,hinv,_⟩
  exact ⟨hok,hinv⟩

@[step] theorem assign_player_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (attacker : U8)
    (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (AdvancedAssignPlayer.assign h hp point holder ho attacker actions hm ha)
  rintro ⟨result,r⟩ ⟨hok,hinv,_⟩
  exact ⟨hok,hinv⟩

end CombatInvariant
