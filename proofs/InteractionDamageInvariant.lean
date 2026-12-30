import InteractionDamageResult
import SpellDamagePreservation

open Aeneas Aeneas.Std mtg_engine
namespace InteractionDamageInvariant
open InteractionResolutionState InteractionDamageResult

theorem preserves {decks g rest spell first second after pruned}
    (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (effect : InteractionEffects.Effects (InteractionStack.popped g rest) spell.targets first second after)
    (post : Post after spell pruned)
    (conserved : InteractionInventory.Conserved (fun p => decks (TwoDeck.player p)) pruned)
    (budget : InteractionObjectBudget.Budget pruned)
    (stable : ∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
      AdvancedDeaths.dead (Array.repeat 240#usize false) p = false) :
    TurnPreserve.Inv decks (completed pruned) := by
  have frame := InteractionDamageCombat.frame effect post
  have active : pruned.active = g.active := by rw [frame]; rfl
  have phase' : pruned.phase = g.phase := by rw [frame]; rfl
  have outcome : pruned.outcome = none := by rw [frame]; exact live
  have rest' : pruned.stack = rest := by rw [frame]; rfl
  have abstract := abstract_result h.toInv live stack effect post
  have entries := InteractionDamageCombat.entries h.toInv effect post
  have valid := h.valid
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,supported,_,noCombat,_⟩ := valid
  refine ⟨⟨?_,?_,?_,?_,?_,?_,h.legacy⟩,?_,?_⟩
  · rw [abstract]
    apply InteractionDamageState.valid h.valid ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ entries.2.1 entries.2.2 ?_
    · have value := phase
      cases hp : g.phase <;> simp [TwoDeck.abstract,TwoDeck.phase,hp] at value ⊢
    · cases hp : g.phase <;> cases hw : g.priority_point <;>
        simpa [TwoDeck.abstract,TwoDeck.phase,InteractionInvariant.HasPriority,hp,hw] using priority
    · simpa only [TwoDeck.abstract,rest'] using InteractionDamageResult.seats h.toInv effect post conserved stable
    · simpa [TwoDeck.boardIds,TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer,
        TwoDeck.permanent,List.map_map,Function.comp_def,InteractionDamageState.resolved,InteractionIdentity.ids]
        using InteractionDamageBoard.ids effect post
    · intro object member
      apply supported object
      change object ∈ rest.val.map (fun spell => (spell.card.val,TwoDeck.player spell.controller)) at member
      simpa [TwoDeck.abstract,stack] using List.mem_append_left [(spell.card.val,TwoDeck.player spell.controller)] member
    · intro main
      have old := noCombat main
      have empty : g.combat.val = [] := List.map_eq_nil_iff.mp old
      change pruned.combat.val.map TwoDeck.combat = []
      rw [InteractionDamageCombat.combat effect post,empty]
      rfl
    · intro c member
      have entry := entries.1 c member
      simpa only [CombatState.Entry,InteractionDamageState.resolved,TwoDeck.abstract,active,phase'] using entry
  · rw [abstract_completed pruned outcome]
    exact (InteractionInventoryBridge.budget pruned).mp budget
  · rw [abstract]
    apply InteractionDamageState.clock h.clock
    intro p
    cases p
    · exact InteractionResolutionFrames.life effect post .One
    · exact InteractionResolutionFrames.life effect post .Two
  · have res := SpellDamagePreservation.post
      (SpellDamagePreservation.effects (SpellResourceAllocation.seats_eq g (InteractionStack.popped g rest) h.resources rfl) effect) post
    unfold completed InteractionDamageResolution.finish
    split_ifs <;> exact SpellResourceAllocation.seats_eq _ _ res rfl
  · have empty : pruned.triggers.pending.val = [] := by rw [frame]; exact h.triggers_empty
    unfold completed InteractionDamageResolution.finish
    split_ifs <;> exact empty
  · have all : ∀ player : Player, ∀ p ∈ (TwoDeck.atPlayer pruned.seats (TwoDeck.player player)).board.val,
        p.token = none ∧ p.plus_one_counters.val ≤ 0 := by
      intro player p hp
      obtain ⟨old,origin,shape⟩ := InteractionResolutionFrames.origin effect post player p hp
      have token := congrArg TwoDeck.Permanent.token shape
      have counter := congrArg TwoDeck.Permanent.plusOneCounters shape
      simp only [InteractionEffectFrames.shape,TwoDeck.permanent] at token counter
      have oldPlain := DeploymentInvariant.plain_at h.toInv player old origin
      exact ⟨token ▸ oldPlain.1,by omega⟩
    have plain : DeploymentPlain.Plain pruned :=
      ⟨by intro i; fin_cases i; exact fun p hp => (all .One p hp).1; exact fun p hp => (all .Two p hp).1,
       by intro i; fin_cases i; exact fun p hp => (all .One p hp).2; exact fun p hp => (all .Two p hp).2⟩
    unfold completed InteractionDamageResolution.finish
    split_ifs <;> exact plain
  · rw [abstract]
    apply InteractionDamageState.draws h.draws (by simp [TwoDeck.abstract,live])
    intro p
    have after_frame := (InteractionEffectFrames.effects effect).1
    have pruned_frame := InteractionResolutionFrames.post post
    have raw : ∀ player : Player,
        (TwoDeck.atPlayer pruned.seats (TwoDeck.player player)).library =
          (TwoDeck.atPlayer g.seats (TwoDeck.player player)).library := by
      intro player
      rw [((pruned_frame.2 player).2.2.1)]
      cases player
      · exact (after_frame.2 0).2.1
      · exact (after_frame.2 1).2.1
    cases p
    · exact congrArg (fun lib => lib.val.map UScalar.val) (raw .One)
    · exact congrArg (fun lib => lib.val.map UScalar.val) (raw .Two)
  · have perm := SpellDamagePreservation.permanents
      (SpellBoardTypes.seats_eq g (InteractionStack.popped g rest) h.permanents rfl) effect post
    unfold completed InteractionDamageResolution.finish
    split_ifs <;> exact SpellBoardTypes.seats_eq _ _ perm rfl

/-- Actual damage resolution derives every arithmetic/domain premise from the
    common invariant and preserves it after all instructions, SBAs and pruning. -/
@[step] theorem resolves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none) (stack : g.stack.val = rest.val ++ [spell])
    (first second : U16) (ability : (Mana.facts spell.card).ability = .Damage first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      TurnPreserve.Inv decks {r with actor := r.active} ⦄ := by
  have conserved := InteractionInventoryBridge.conserved h.toInv
  have domain := CombatSnapshot.domain h.toInv
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have supported := DeploymentResolveInvariant.stack_supported h.toInv spell member
  have ready := InteractionResolutionDomain.ready h.toInv _ (InteractionResolutionDomain.damage_bound spell.card supported first second ability)
  apply WP.spec_mono (WP.spec_and (InteractionResolutionDomain.damage h.toInv rest spell ordinary stack first second ability)
    (InteractionDamageInventory.preserves_full _ g conserved h.plain.1 rest spell ordinary stack first second ability ready
      (CombatInvariant.combat_bound h.toInv) (fun c hc => (domain.references c hc).2.1)))
  rintro r ⟨⟨pruned,result,active,remaining,mana,protocol,stable,after,effect,post⟩,cards,frame⟩
  have budget := InteractionDamageBudget.resolution_budget _ g r conserved cards
    ((InteractionInventoryBridge.budget g).mpr h.budget) rest spell stack frame
  have pruned_cards : InteractionInventory.Conserved (fun p => decks (TwoDeck.player p)) pruned := by
    intro p
    have card := cards p
    rw [result,InteractionInventoryResolution.finishing_conserves] at card
    exact card
  have pruned_budget : InteractionObjectBudget.Budget pruned := by
    rw [result] at budget
    unfold InteractionDamageResolution.finish at budget
    split_ifs at budget <;> exact budget
  have valid := preserves h phase priority live stack effect post pruned_cards pruned_budget stable
  have completed_eq : {r with actor := r.active} = completed pruned := by
    rw [result]
    unfold completed InteractionDamageResolution.finish
    split_ifs <;> rfl
  rwa [completed_eq]

end InteractionDamageInvariant
