import ManaOrderSpellTransport
import ManaOrderProgramTransport
import SpellPostBridge
import ManaOrderAbilityResolution

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderSpellResolution
open ManaObservation ManaOrder ManaOrderCleanup ManaOrderSpellTransport

theorem removed {s t a b} (e : Seats s t)
    (ha : InteractionResolutionState.Removed s a) (hb : InteractionResolutionState.Removed t b) : Seats a b := by
  refine ⟨ha.1.trans (e.life.trans hb.1.symm),ha.2.1.trans (e.hand.trans hb.2.1.symm),
    ha.2.2.1.trans (e.library.trans hb.2.2.1.symm),?_,?_,?_⟩
  · apply alloc.vec.Vec.ext
    rw [ha.2.2.2.1,hb.2.2.2.1,e.graveyard,(ManaOrder.survivors e.board (Array.repeat 240#usize false)).2]
  · rw [ha.2.2.2.2,hb.2.2.2.2]
    exact (ManaOrder.survivors e.board (Array.repeat 240#usize false)).1
  · rw [ha.2.2.2.2,hb.2.2.2.2]
    exact ManaColorOrder.survivors e.colors (Array.repeat 240#usize false)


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

theorem program_finish {g h} (same : State g h) (controller : Player) (failed : Bool) :
    State (SpellProgram.finish g controller failed) (SpellProgram.finish h controller failed) := by
  have life : ∀ p, (TwoDeck.atPlayer g.seats (TwoDeck.player p)).life =
      (TwoDeck.atPlayer h.seats (TwoDeck.player p)).life := same.life
  unfold SpellProgram.finish SpellProgram.loses
  simp only [life]
  split <;> first | exact same | exact {same with outcome := rfl}

theorem after_cards {g r spell program failed}
    (ready : ManaOrderProgramTransport.Ready g) (supported : spell.card.val < 52)
    (ability : (Mana.facts spell.card).ability = .Spell program)
    (effect : SpellProgram.Executed g r spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed) :
    ∀ i : Fin 2, ∀ p ∈ r.seats.val[i.val].board.val, p.card.val < 52 := by
  have facts := SpellProgramFacts.executed g r spell program _ _ failed supported ability effect
  intro i p hp
  obtain ⟨old,member,origin⟩ := facts.origins i p hp
  have bound : old.card.val < 52 := by
    fin_cases i
    · exact ready.cards old (List.mem_append_left _ member)
    · exact ready.cards old (List.mem_append_right _ member)
  rw [← origin.1.2.1]
  exact bound

theorem resolution {g h a b spell} (e : State g h)
    (ready : ManaOrderProgramTransport.Ready g) (ready' : ManaOrderProgramTransport.Ready h)
    (supported : spell.card.val < 52)
    (ordinary : spell.ability = none)
    (ha : ActivatedResolveEffect.Effect g spell a)
    (hb : ActivatedResolveEffect.Effect h spell b) : State a b := by
  simp only [ActivatedResolveEffect.Effect,ordinary] at ha hb
  rcases ha with ⟨nonDamage,nonProgram,creatureA⟩ |
    ⟨first,second,after,pruned,ability,damageA,postA,rfl⟩ |
    ⟨program,after,pruned,failed,ability,executedA,postA,rfl⟩
  · rcases hb with ⟨_,_,creatureB⟩ | ⟨first,second,after,pruned,ability,_⟩ | ⟨program,after,pruned,failed,ability,_⟩
    · exact creature e creatureA creatureB
    · exact False.elim (nonDamage first second ability)
    · exact False.elim (nonProgram program ability)
  · rcases hb with ⟨nonDamage,_,_⟩ | ⟨first',second',after',pruned',ability',damageB,postB,rfl⟩ |
      ⟨program,after',pruned',failed',ability',_⟩
    · exact False.elim (nonDamage first second ability)
    · have eqAmounts := ability.symm.trans ability'
      cases eqAmounts
      exact finish (post (effects e damageA damageB) postA postB)
    · cases ability.symm.trans ability'
  · rcases hb with ⟨_,nonProgram,_⟩ | ⟨first',second',after',pruned',ability',_⟩ |
      ⟨program',after',pruned',failed',ability',executedB,postB,rfl⟩
    · exact False.elim (nonProgram program ability)
    · cases ability.symm.trans ability'
    · have eqProgram := ability.symm.trans ability'
      cases eqProgram
      have paired := ManaOrderProgramTransport.executed e ready ready' supported ability executedA executedB
      have stable := post paired.1
        (SpellPostBridge.post postA (after_cards ready supported ability executedA))
        (SpellPostBridge.post postB (after_cards ready' supported ability executedB))
      rw [paired.2]
      exact program_finish stable spell.controller failed'

theorem ready {decks g} (domain : ActivatedInvariant.Domain decks g) (rest : alloc.vec.Vec StackSpell) :
    ManaOrderProgramTransport.Ready (InteractionStack.popped g rest) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with one | two
    · exact ActivatedAttack.board_cards decks g domain.structural.inventory domain.structural.legacy .One p one
    · exact ActivatedAttack.board_cards decks g domain.structural.inventory domain.structural.legacy .Two p two
  · exact domain.structural.identities.unique
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact domain.plain.1 0 p hp
    · exact domain.plain.1 1 p hp

/-- Two corresponding states pop the same LIFO object, resolve the same announced
choices and return decision ownership to the active player. -/
theorem resolved {decks decks' g h a b} (e : State g h)
    (domain : ActivatedInvariant.Domain decks g) (domain' : ActivatedInvariant.Domain decks' h)
    (ha : ActivatedPassEffect.Resolved g a) (hb : ActivatedPassEffect.Resolved h b) : State a b := by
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
  have member : spell ∈ g.stack.val := by rw [← stack]; simp
  have er : State result result' := by
    cases payload : spell.ability with
    | none =>
      have supported := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member payload domain.structural.legacy
      exact resolution popped (ready domain rest) (ready domain' rest) supported payload resolves resolves'
    | some captured =>
      obtain ⟨source,program⟩ := captured
      obtain ⟨registered,ability,definition,effect⟩ := domain.structural.payload spell member source program payload
      have selected := ActivatedRegistry.program_shape spell.card registered ability program definition effect
      simp only [ActivatedResolveEffect.Effect,payload] at resolves resolves'
      obtain ⟨after,pruned,failed,run,cleaned,rfl⟩ := resolves
      obtain ⟨after',pruned',failed',run',cleaned',rfl⟩ := resolves'
      have executed := ManaOrderAbilityResolution.executed popped selected run run'
      have cards (game : Game) {ds} (dom : ActivatedInvariant.Domain ds game) :
          ∀ i : Fin 2, ∀ p ∈ (InteractionStack.popped game rest).seats.val[i.val].board.val, p.card.val < 52 := by
        intro i p hp
        fin_cases i
        · exact ActivatedAttack.board_cards ds game dom.structural.inventory dom.structural.legacy .One p hp
        · exact ActivatedAttack.board_cards ds game dom.structural.inventory dom.structural.legacy .Two p hp
      have leftCards := InteractionResourceResolution.retained_cards (cards g domain)
        (SpellObjects.executed _ after spell program _ _ failed (ActivatedRegistry.no_allocation program selected) run)
      have rightCards := InteractionResourceResolution.retained_cards (cards h domain')
        (SpellObjects.executed _ after' spell program _ _ failed' (ActivatedRegistry.no_allocation program selected) run')
      have cleaned := ManaOrderAbilityResolution.post executed.1 leftCards rightCards cleaned cleaned'
      rw [executed.2]
      exact program_finish cleaned spell.controller failed'
  exact {er with actor := er.active}

#print axioms resolved
end ManaOrderSpellResolution
