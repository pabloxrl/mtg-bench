import SpellPost
import ActivatedResolution

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPost
open OpeningTransition OpeningActions InteractionEffects SpellPost

/-- Ability cleanup has no physical spell card to append to a graveyard. -/
structure Ready (g : Game) : Prop where
  seats : ∀ i : Fin 2, SeatDomain g.seats.val[i.val]
  combat : g.combat.length ≤ 40
  blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40

def cleared (g : Game) (s0 s1 : Seat) : Game :=
  {g with seats := (g.seats.set 0#usize s0).set 1#usize s1}

def Post (g pruned : Game) : Prop :=
  ∃ (s0 s1 : Seat), Removed g.seats.val[0] s0 ∧ Removed g.seats.val[1] s1 ∧
    pruned = {cleared g s0 s1 with combat := pruned.combat} ∧
    pruned.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries (cleared g s0 s1) g.combat.val

theorem cleanup (g : Game) (h : Ready g) :
    ∃ (s0 s1 : Seat) (pruned : Game),
      Seat.remove_lethal g.seats.val[0] (Array.repeat 240#usize false) = .ok s0 ∧
      Seat.remove_lethal (g.seats.set 0#usize s0).val[1] (Array.repeat 240#usize false) = .ok s1 ∧
      Game.surviving_combat (cleared g s0 s1) = .ok pruned ∧ Post g pruned := by
  have d0 := h.seats 0
  have d1 := h.seats 1
  obtain ⟨s0,hs0,hl0,hh0,hlib0,hg0,hb0⟩ := exact_result _ _
    (SpellStateBased.remove_checked g.seats.val[0] (Array.repeat 240#usize false)
      d0.board d0.grave d0.cards d0.ids d0.toughness)
  obtain ⟨s1,hs1,hl1,hh1,hlib1,hg1,hb1⟩ := exact_result _ _
    (SpellStateBased.remove_checked g.seats.val[1] (Array.repeat 240#usize false)
      d1.board d1.grave d1.cards d1.ids d1.toughness)
  have rem0 : Removed g.seats.val[0] s0 := ⟨hl0,hh0,hlib0,hg0,hb0⟩
  have rem1 : Removed g.seats.val[1] s1 := ⟨hl1,hh1,hlib1,hg1,hb1⟩
  have dr0 := removed_domain _ _ d0 rem0
  have dr1 := removed_domain _ _ d1 rem1
  let result := cleared g s0 s1
  have boards : ∀ p, (AdvancedSurvivors.board result p).length ≤ 40 := by
    intro p
    cases p
    · simpa [result,cleared,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using dr0.1
    · simpa [result,cleared,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using dr1.1
  have unique : ∀ player, ∀ p ∈ (AdvancedSurvivors.board result player).val,
      ∀ q ∈ (AdvancedSurvivors.board result player).val, p.id = q.id → p = q := by
    intro player
    cases player
    · simpa [result,cleared,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using dr0.2
    · simpa [result,cleared,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using dr1.2
  obtain ⟨pruned,hprune,hframe,hcombat⟩ := exact_result _ _
    (AdvancedSurvivors.retain result h.combat boards unique h.blockers)
  refine ⟨s0,s1,pruned,hs0,?_,hprune,s0,s1,rem0,rem1,hframe,hcombat⟩
  simpa [Array.set_val_eq] using hs1


structure Composition (g : Game) (spell : StackSpell) (program : spells.Program) : Prop where
  targets : SpellTargets.Ready g
  head : SpellInstruction.Ready g spell program.first
  next : ∀ middle failedHead,
    SpellInstruction.Effect g spell program.first
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failedHead middle →
    ∀ instruction, program.second = some instruction → SpellInstruction.Ready middle spell instruction
  post : ∀ after failed,
    SpellProgram.Executed g after spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed → Ready after

@[step] theorem resolve (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source, program))
    (targets : SpellTargets.Ready g)
    (head : SpellInstruction.Ready g spell program.first)
    (next : ∀ middle failedHead,
      SpellInstruction.Effect g spell program.first
        (SpellTargets.slotLegal g program spell.targets .First)
        (SpellTargets.slotLegal g program spell.targets .Second) failedHead middle →
      ∀ instruction, program.second = some instruction → SpellInstruction.Ready middle spell instruction)
    (post : ∀ after failed,
      SpellProgram.Executed g after spell program
        (SpellTargets.slotLegal g program spell.targets .First)
        (SpellTargets.slotLegal g program spell.targets .Second) failed → Ready after) :
    spells.Game.resolve_program g spell program ⦃ r =>
      ∃ after failed pruned,
        SpellProgram.Executed g after spell program
          (SpellTargets.slotLegal g program spell.targets .First)
          (SpellTargets.slotLegal g program spell.targets .Second) failed ∧
        Post after pruned ∧ r = SpellProgram.finish pruned spell.controller failed ⦄ := by
  obtain ⟨result,he,hex⟩ := exact_result _ _ (SpellProgram.effects_refines g spell program
    (SpellTargets.slotLegal g program spell.targets .First)
    (SpellTargets.slotLegal g program spell.targets .Second) head next)
  obtain ⟨after,failed⟩ := result
  have domain := post after failed hex
  obtain ⟨s0,s1,pruned,h0,h1,hprune,hpost⟩ := cleanup after domain
  have removal := TriggerLegacyDeaths.removal_eq after (Array.repeat 240#usize false)
    (fun i => (domain.seats i).board) (fun i => (domain.seats i).cards)
    (fun i => (domain.seats i).ids) (fun i p hp =>
      PermanentToughness.succeeds p (by have := (domain.seats i).cards p hp; omega) ((domain.seats i).toughness p hp))
  rw [h0] at removal
  simp only [bind_ok] at removal
  rw [h1] at removal
  simp only [bind_ok] at removal
  step with ActivatedResolution.resolves g after spell program source payload targets failed he s0 s1 pruned
    ⟨removal,hprune⟩
    as ⟨r,hr⟩
  exact ⟨after,failed,pruned,hex,hpost,hr⟩

#print axioms resolve
#print axioms cleanup
end ActivatedPost
