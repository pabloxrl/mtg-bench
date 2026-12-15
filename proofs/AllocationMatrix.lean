import AllocationBatch

open Aeneas Aeneas.Std mtg_engine
namespace AllocationMatrix
open AdvancedAllocationTargets AdvancedAllocationLegality AdvancedAllocationContext

abbrev Point := AdvancedAllocationMatrix.Point
export AdvancedAllocationMatrix (point_unique target_exists)

theorem snapshot_ids {decks before full} (hg : InterfaceSafety.Domain decks before)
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
    rcases hg.state.toInv.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_,_⟩
    simpa [TwoDeck.abstract,TwoDeck.combat,List.map_map,Function.comp_def] using hn
  have hnb : (before.combat.val.flatMap (fun c => c.blockers.val.map UScalar.val)).Nodup := by
    rcases hg.state.toInv.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_⟩
    simpa [TwoDeck.abstract,TwoDeck.combat,List.flatMap_map,Function.comp_def] using hn
  constructor
  · rw [ha]
    apply List.Nodup.of_map (f := fun x : U8 => x.val)
    simpa [List.map_map,Function.comp_def] using hna
  · have hn : (full.combat.val.flatMap (fun c => c.blockers.val)).Nodup := by
      rw [hb]
      apply List.Nodup.of_map (f := fun x : U8 => x.val)
      simpa [List.map_flatMap,Function.comp_def] using hnb
    exact (List.nodup_flatMap.mp hn).1

/-- The first matrix and any subsequent normal-step matrix are reconstructed
    from the actual batch. The caller does not supply a matching target. -/
def Targets (g after : Game) : Prop := ∃ t, Fits g t ∧
  (AdvancedAllocationTargets.Resolved g t after ∨
    ∃ middle, AdvancedAllocationTargets.Resolved g t middle ∧ AllocationBatch.Resolved middle after)

theorem resolved_target {g after} (h : AllocationBatch.Resolved g after) : Targets g after := by
  cases h with
  | complete t ht hr hp => exact ⟨t,ht,Or.inl hr⟩
  | next t middle ht hr hf hp hn ho tail => exact ⟨t,ht,Or.inr ⟨middle,hr,tail⟩⟩

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Damage → ∀ xs last, AllocationBatch.Prefix g xs last → last.phase = .Main2 →
        Targets g last ⦄ := by
  apply WP.spec_mono (AllocationBatch.initialized seed decks past)
  intro g h hp xs last run hl
  exact resolved_target (h hp xs last run hl)

def Finished (g after : Game) : Prop := ∃ initial,
  initial.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly g) ∧
  initial = {AdvancedGameDomain.prepare g with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty} ∧
  AllocationBatch.Resolved initial after

theorem started_matrix {decks g initial} (h : CombatInvariant.Inv decks g)
    (hf : initial = {AdvancedGameDomain.prepare g with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty}) : MatrixDomain initial := by
  have hd := CombatPending.domain h
  have hi := AdvancedAllocationMatrix.initialized_ids h
  have hl := (CombatSnapshot.domain h).references
  rw [hf]
  exact ⟨⟨hd.combat_bound,hd.board_bound,hd.active_cards,hd.unique,hd.attackers,hd.assignments⟩,
    hi.1,hi.2,fun c hc => (hl c hc).1⟩

theorem finish_sound {decks g middle xs last} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none)
    (hr : Game.apply g g.actor .FinishBlocks = .ok (.Ok (),middle))
    (run : AllocationBatch.Prefix middle xs last) (hlast : last.phase = .Main2) : Finished g last := by
  have hs := Composition.step_refines hg g.actor .FinishBlocks
  rw [hr] at hs
  simp only [WP.spec_ok] at hs
  obtain ⟨initial,hearly,hframe,he⟩ := hs.1.2.2 rfl
  have hmatrix := started_matrix hg.state.toInv hframe
  have hzero : PlayerSafe initial := by
    apply zero
    rw [hframe]
    exact non_damage_zero (g := g) hg.state.toInv (by simp [hp])
  have hphase : initial.phase = .Damage := by rw [hframe]
  have he' := he
  refine ⟨initial,hearly,hframe,?_⟩
  have completed (hn : AdvancedPending.Next initial none) (hpm : middle.phase = .Main2) :
      AllocationBatch.Resolved initial last := by
    obtain ⟨_,rfl⟩ := AllocationBatch.stopped hs.2 hpm run
    exact AllocationBatch.completed hmatrix rfl (fun _ ht => ht) hzero hn he' hpm
  cases he with
  | pending i hn => exact AllocationBatch.sound hs.2 hzero hphase run hlast
  | normal first hn hf heffect => exact completed hn rfl
  | early_terminal first hn hf heffect hout => exact completed hn rfl
  | early_normal first second final hn hf heffect hout hprune hp' hl => exact completed hn rfl
  | early_pending first second i hn hf heffect hout hprune hp' =>
    obtain ⟨t,ht⟩ := hmatrix.target
    have hfit := AdvancedAllocationMatrix.target_legal hmatrix.toDomain ht hn hzero
    have hpm : middle.phase = .Damage := by
      rw [hprune.1,AdvancedEffectFacts.frame heffect]
      exact hphase
    have hfm : middle.first_damage_step = false := by rw [hprune.1]; rfl
    have hom : middle.outcome = none := by rw [hprune.1]; exact hout
    exact .next t middle hfit ⟨initial,rfl,ht,hn,he'⟩ hf hpm hfm hom
      (AllocationBatch.sound hs.2 (advance hzero he') hpm run hlast)

theorem initialized_finish (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Block → g.outcome = none →
        Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧
          ∀ xs last, AllocationBatch.Prefix r.2 xs last → last.phase = .Main2 → Finished g last ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks past)
  rintro g ⟨initial,hi,history,hg⟩ hp ho
  obtain ⟨⟨result,middle⟩,hr,hok,hd⟩ := InterfaceClone.returns
    (CombatInvariant.finish_blocks_valid hg.state.toInv hp ho)
  dsimp only at hok
  rw [hok] at hr
  rw [hr]
  simp only [WP.spec_ok]
  exact ⟨True.intro,fun xs last run hlast => finish_sound hg hp ho hr run hlast⟩

end AllocationMatrix
