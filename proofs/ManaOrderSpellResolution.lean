import ManaOrderSpellTransport

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderSpellResolution
open ManaObservation ManaOrder ManaOrderCleanup ManaOrderSpellTransport

theorem removed {s t a b} (e : Seats s t)
    (ha : InteractionResolutionState.Removed s a) (hb : InteractionResolutionState.Removed t b) : Seats a b :=
  ManaOrderResolution.killed e ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2⟩
    ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2⟩

set_option maxHeartbeats 1500000 in
theorem post {g h a b spell} (e : State g h)
    (ha : InteractionResolutionState.Post g spell a)
    (hb : InteractionResolutionState.Post h spell b) : State a b := by
  obtain ⟨grave,s0,s1,cards,zero,one,frame,combat⟩ := ha
  obtain ⟨grave',t0,t1,cards',zero',one',frame',combat'⟩ := hb
  have old : Seats (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller))
      (TwoDeck.atPlayer h.seats (TwoDeck.player spell.controller)) := seats e spell.controller
  have graves : grave = grave' := by
    apply alloc.vec.Vec.ext
    rw [cards,cards',old.graveyard]
  subst grave'
  have placed := replaced e spell.controller
    (show Seats {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with graveyard := grave}
      {TwoDeck.atPlayer h.seats (TwoDeck.player spell.controller) with graveyard := grave} from
      {old with graveyard := rfl})
  have zeroSeat := removed (seats placed .One) zero zero'
  have oneSeat := removed (seats placed .Two) one one'
  have cleared : State (InteractionResolutionState.cleared g spell grave s0 s1)
      (InteractionResolutionState.cleared h spell grave t0 t1) := pair placed zeroSeat oneSeat
  have entries := ManaOrderCombatState.entries cleared g.combat.val
  have combatSame : a.combat = b.combat := by
    apply alloc.vec.Vec.ext
    apply ManaOrderCombatState.combat_list
    rw [combat,combat',entries,e.combat]
  rw [frame,frame']
  exact {cleared with combat := combatSame}

theorem finish {g h} (e : State g h) :
    State (InteractionDamageResolution.finish g) (InteractionDamageResolution.finish h) := by
  have zero : g.seats[0].life = h.seats[0].life := e.life .One
  have one : g.seats[1].life = h.seats[1].life := e.life .Two
  unfold InteractionDamageResolution.finish
  rw [← zero,← one]
  split_ifs <;> first | exact e | exact {e with outcome := rfl}

theorem resolution {g h a b spell} (e : State g h)
    (ha : InteractionPassEffect.Resolution g spell a)
    (hb : InteractionPassEffect.Resolution h spell b) : State a b := by
  rcases ha with ⟨nonDamage,creatureA⟩ | ⟨first,second,after,pruned,ability,damageA,postA,rfl⟩
  · rcases hb with ⟨_,creatureB⟩ | ⟨first,second,after,pruned,ability,_⟩
    · exact creature e creatureA creatureB
    · exact False.elim (nonDamage first second ability)
  · rcases hb with ⟨nonDamage,_⟩ | ⟨first',second',after',pruned',ability',damageB,postB,rfl⟩
    · exact False.elim (nonDamage first second ability)
    · have eqAmounts := ability.symm.trans ability'
      cases eqAmounts
      exact finish (post (effects e damageA damageB) postA postB)

/-- Two corresponding states pop the same LIFO object, resolve the same announced
choices and return decision ownership to the active player. -/
theorem resolved {g h a b} (e : State g h)
    (ha : InteractionPassEffect.Resolved g a) (hb : InteractionPassEffect.Resolved h b) : State a b := by
  obtain ⟨rest,spell,result,stack,resolves,rfl⟩ := ha
  obtain ⟨rest',spell',result',stack',resolves',rfl⟩ := hb
  have eqStack := stack.trans (congrArg alloc.vec.Vec.val e.stack |>.trans stack'.symm)
  have eqParts := List.append_inj_right' eqStack (by simp)
  have spellSame : spell = spell' := by simpa using eqParts
  subst spell'
  have restSame : rest = rest' := by
    apply alloc.vec.Vec.ext
    exact List.append_cancel_right eqStack
  subst rest'
  have popped : State (InteractionStack.popped g rest) (InteractionStack.popped h rest) :=
    {e with stack := rfl, priority := by simp only [InteractionStack.popped,e.priority]}
  have er := resolution popped resolves resolves'
  exact {er with actor := er.active}

end ManaOrderSpellResolution
