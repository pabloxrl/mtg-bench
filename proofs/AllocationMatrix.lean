import AllocationBatch

open Aeneas Aeneas.Std mtg_engine
namespace AllocationMatrix
open AdvancedAllocationTargets AdvancedAllocationLegality AdvancedAllocationContext

abbrev Point := AdvancedAllocationMatrix.Point
export AdvancedAllocationMatrix (point_unique target_exists)

theorem snapshot_ids {decks before full} (hg : ActivatedGlobal.Live decks before)
    (hs : snapshot full = snapshot before) :
    (full.combat.val.map Combat.attacker).Nodup ∧
      ∀ c ∈ full.combat.val, c.blockers.val.Nodup := by
  have hshape : full.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)) =
      before.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)) := by
    simp only [snapshot,AdvancedAllocationTargets.snapshot,Prod.mk.injEq] at hs
    tauto
  have ha := congrArg (List.map Prod.fst) hshape
  simp only [List.map_map,Function.comp_def] at ha
  have hb := congrArg (List.flatMap (fun x => x.2.1.val)) hshape
  simp only [List.flatMap_map,Function.comp_def] at hb
  have hna : (before.combat.val.map (fun c => c.attacker.val)).Nodup := by
    simpa [TwoDeck.combat,List.map_map,Function.comp_def] using hg.state.live.combat.combat.attackers
  have hnb : (before.combat.val.flatMap (fun c => c.blockers.val.map UScalar.val)).Nodup := by
    simpa [TwoDeck.combat,List.flatMap_map,Function.comp_def] using hg.state.live.combat.combat.blockers
  constructor
  · rw [ha]
    apply List.Nodup.of_map (f := fun x : U8 => x.val)
    simpa [List.map_map,Function.comp_def] using hna
  · have hn : (full.combat.val.flatMap (fun c => c.blockers.val)).Nodup := by
      rw [hb]
      apply List.Nodup.of_map (f := fun x : U8 => x.val)
      simpa [List.map_flatMap,Function.comp_def] using hnb
    exact (List.nodup_flatMap.mp hn).1

/-- The matrix is reconstructed from the actual allocation batch, ending at
its response window. Subsequent damage steps have separately audited matrices. -/
def Targets (g after : Game) : Prop := ∃ t, Fits g t ∧
  AdvancedAllocationTargets.Resolved g t after ∧ AllocationBatch.Stopped after

theorem resolved_target {g after} (h : AllocationBatch.Resolved g after) : Targets g after := by
  cases h with
  | complete t ht hr hp => exact ⟨t,ht,hr,hp⟩

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Damage → g.priority_point = none →
      ∀ xs last, AllocationBatch.Prefix g xs last → AllocationBatch.Stopped last →
        Targets g last ⦄ := by
  apply WP.spec_mono (AllocationBatch.initialized seed decks legacy past)
  intro g h hp point xs last run hl
  exact resolved_target (h hp point xs last run hl)

def Finished (g after : Game) : Prop :=
  after = InteractionCombatAdvance.opened g .AfterBlockers

theorem started_matrix {decks g initial} (h : CombatInvariant.Inv decks g)
    (hf : initial = {AdvancedGameDomain.prepare g with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty}) : MatrixDomain initial := by
  have hd := CombatPending.domain h
  have hi := AdvancedAllocationMatrix.initialized_ids h
  have hl := (CombatSnapshot.domain h).references
  rw [hf]
  exact ⟨⟨hd.combat_bound,hd.board_bound,hd.active_cards,hd.power_budget,hd.unique,hd.attackers,hd.assignments⟩,
    hi.1,hi.2,fun c hc => (hl c hc).1⟩

theorem finish_sound {decks g middle} (hg : InterfaceSafety.Domain decks g)
    (hr : Game.apply g g.actor .FinishBlocks = .ok (.Ok (),middle)) : Finished g middle := by
  have hs := Composition.step_refines hg g.actor .FinishBlocks
  rw [hr,WP.spec_ok] at hs
  exact hs.1.2.2 rfl

/-- Finishing blockers opens the real response window. Every subsequent
actual response history preserves the allocation safety conditions, so any
later closed damage batch has a reconstructed legal matrix. -/
theorem initialized_finish (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Block → g.priority_point = none → g.outcome = none →
        Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Finished g r.2 ∧
          ∀ responses : List (Player × Action), InterfaceReplay.replay r.2 responses ⦃ next =>
            InterfaceSafety.Domain (OpeningRound.get decks) next ∧ Invariant next ∧
            (next.phase = .Damage → next.priority_point = none →
              ∀ xs last, AllocationBatch.Prefix next xs last → AllocationBatch.Stopped last →
                Targets next last) ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (AdvancedAllocationLegality.initialized_safe seed decks legacy past)
  rintro g ⟨hg,safe⟩ hp point ho
  obtain ⟨⟨result,middle⟩,hr,hok,hd⟩ := InterfaceClone.returns
    (ActivatedGlobalDeclarations.blocks_done (OpeningRound.get decks) g (hg ho) ho hp point)
  dsimp only at hok
  rw [hok] at hr
  have preserved := AdvancedAllocationLegality.step hg safe g.actor .FinishBlocks
  rw [hr,WP.spec_ok] at preserved
  rw [hr]
  simp only [WP.spec_ok]
  refine ⟨True.intro,finish_sound hg hr,?_⟩
  intro responses
  apply WP.spec_mono (AdvancedAllocationLegality.history preserved.1 preserved.2 responses)
  rintro next ⟨domain,invariant⟩
  exact ⟨domain,invariant,fun phase closed xs last run stop =>
    resolved_target (AllocationBatch.sound domain invariant.1 phase closed run stop)⟩

#print axioms initialized
#print axioms initialized_finish
end AllocationMatrix
