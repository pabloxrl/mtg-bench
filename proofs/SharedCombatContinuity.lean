import SharedCombatMembership
import TokenObjects

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatContinuity
open SharedCombatMembership AdvancedSurvivors

def key (p : Permanent) : Nat × Bool := (p.id.val,SharedStable.land p)

theorem unchanged (g : Game) : Retained g g := by
  intro player p hp _
  exact ⟨p,hp,rfl,rfl⟩

theorem trans (g middle r : Game) (one : Retained g middle) (two : Retained middle r)
    (allocated : g.next_id.val ≤ middle.next_id.val) : Retained g r := by
  intro player p hp below
  obtain ⟨q,hq,idq,kindq⟩ := two player p hp (lt_of_lt_of_le below allocated)
  obtain ⟨old,hold,ido,kindo⟩ := one player q hq (by rw [idq]; exact below)
  exact ⟨old,hold,ido.trans idq,kindo.trans kindq⟩

theorem sublists (g r : Game)
    (objects : ∀ i : Fin 2, (r.seats.val[i.val].board.val.map key).Sublist
      (g.seats.val[i.val].board.val.map key)) : Retained g r := by
  intro player p hp _
  have sub : ((board r player).val.map key).Sublist ((board g player).val.map key) := by
    cases player
    · exact objects 0
    · exact objects 1
  obtain ⟨q,hq,equal⟩ := List.mem_map.mp (sub.subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  exact ⟨q,hq,UScalar.eq_of_val_eq (congrArg Prod.fst equal),congrArg Prod.snd equal⟩

/-- Allocation only appends identities at or above the prior fresh-ID frontier.
An old combat reference cannot be satisfied by one of the new token objects. -/
theorem allocated (g : Game) (origin : cards.Card) (definition : tokens.Definition)
    (controller : Player) (amount : U16) (objects : alloc.vec.Vec Permanent) (next : U8)
    (shape : objects.val.map TokenObjects.view = (TokenAllocation.seatAt g controller).board.val.map TokenObjects.view ++
      TokenObjects.created g.next_id.val origin definition amount.val) :
    Retained g (TokenObjects.updated g controller objects next) := by
  have old : ∀ p ∈ objects.val, p.id.val < g.next_id.val →
      p ∈ (TokenAllocation.seatAt g controller).board.val := by
    intro p hp below
    have member : TokenObjects.view p ∈ objects.val.map TokenObjects.view := List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [shape] at member
    rcases List.mem_append.mp member with prior | token
    · obtain ⟨q,hq,equal⟩ := List.mem_map.mp prior
      exact (TokenObjects.view_injective equal) ▸ hq
    · obtain ⟨n,_,equal⟩ := List.mem_map.mp token
      have ids := congrArg Prod.fst equal
      change g.next_id.val + n = p.id.val at ids
      omega
  intro player p hp below
  by_cases same : player = controller
  · subst player
    have inside : p ∈ objects.val := by
      cases controller <;>
        simpa [TokenObjects.updated,AdvancedSurvivors.board,TokenAllocation.seatAt,
          TokenAllocation.seatIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using hp
    exact ⟨p,by cases controller <;> simpa [AdvancedSurvivors.board,TokenAllocation.seatAt,TokenAllocation.seatIndex,TwoDeck.atPlayer,TwoDeck.player] using old p inside below,rfl,rfl⟩
  · have inside : p ∈ (board g player).val := by
      cases player <;> cases controller <;>
        simp_all [TokenObjects.updated,AdvancedSurvivors.board,TokenAllocation.seatAt,
          TokenAllocation.seatIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
    exact ⟨p,inside,rfl,rfl⟩

#print axioms trans
#print axioms sublists
#print axioms allocated
end SharedCombatContinuity
