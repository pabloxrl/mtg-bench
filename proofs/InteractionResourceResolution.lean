import InteractionResourceActivation
import SpellLandPreservation

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResourceResolution
open ManaGame

/-- Damage changes neither land identity nor its tapped flag. -/
theorem effects {g r targets first second} (h : InteractionEffects.Effects g targets first second r) :
    Counts g r ∧ r.mana = g.mana := by
  have frame := InteractionEffectFrames.effects h
  constructor
  · intro p
    have shape := (frame.2 p).2
    constructor
    · apply lands_flags
      have flags := congrArg (List.map fun p : TwoDeck.Permanent => p.card == 0 || p.card == 7 || p.card == 19 || p.card == 37) shape
      simp only [List.map_map,Function.comp_def,InteractionEffectFrames.shape,TwoDeck.permanent] at flags
      exact flags
    · apply ready_flags
      have flags := congrArg (List.map fun p : TwoDeck.Permanent =>
        (p.card == 0 || p.card == 7 || p.card == 19 || p.card == 37) && !p.tapped) shape
      simp only [List.map_map,Function.comp_def,InteractionEffectFrames.shape,TwoDeck.permanent] at flags
      exact flags
  · rw [frame.1.1]

theorem post {g spell r} (h : InteractionResolutionState.Post g spell r) :
    Counts g r ∧ r.mana = g.mana := by
  obtain ⟨grave,s0,s1,cards,zero,one,frame,combat⟩ := h
  have zland := congrArg lands zero.2.2.2.2
  have zready := congrArg ready zero.2.2.2.2
  have oland := congrArg lands one.2.2.2.2
  have oready := congrArg ready one.2.2.2.2
  simp only [lands_survivors,ready_survivors] at zland zready oland oready
  constructor
  · intro p
    rw [frame]
    clear frame combat
    cases controller : spell.controller <;> cases p <;>
      simp_all [TurnCleanup.seatAt,InteractionCleanup.seatAt,InteractionResolutionState.cleared,
        InteractionResolutionState.seated,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
        OpeningTransition.actorIndex]
  · rw [frame]; rfl

theorem creature {g spell r} (nonland : ¬TwoDeck.land spell.card.val)
    (h : InteractionResolver.CreatureResult g spell r) : Counts g r ∧ r.mana = g.mana := by
  obtain ⟨board,next,number,cards,frame⟩ := h
  have flag : (spell.card.val == 0 || spell.card.val == 7 || spell.card.val == 19 || spell.card.val == 37) = false := by
    simpa [TwoDeck.land,Bool.or_eq_false_iff,beq_eq_false_iff_ne,not_or,and_assoc] using nonland
  constructor
  · intro p
    rw [frame]
    cases controller : spell.controller <;> cases p <;>
      simp [TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player,
        Array.set_val_eq,OpeningTransition.actorIndex,cards,lands_append,ready_append,
        lands,ready,land,Mana.available,flag,controller]
  · rw [frame]

theorem finish (g : Game) : Counts g (InteractionDamageResolution.finish g) ∧
    (InteractionDamageResolution.finish g).mana = g.mana := by
  unfold InteractionDamageResolution.finish
  split_ifs <;> exact ⟨fun _ => ⟨rfl,rfl⟩,rfl⟩

/-- The ordered land projection retains enough information for total and ready
    counts, as well as future per-color resource comparisons. -/
theorem land_counts {g r} (preserved : SpellLandPreservation.Preserved g r) : Counts g r := by
  classical
  have lengths (ps : List Permanent) : (SpellLandPreservation.board ps).length = lands ps := by
    simp only [SpellLandPreservation.board,List.length_map,lands]
    congr 1
    apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [land,TwoDeck.land,or_assoc]
  have ready_lengths (ps : List Permanent) :
      ((SpellLandPreservation.board ps).filter (fun p => !p.2)).length = ready ps := by
    simp only [SpellLandPreservation.board,List.filter_map,List.length_map,List.filter_filter,ready]
    congr 1
    apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    simp [Mana.available,TwoDeck.land,or_assoc,and_comm]
  intro player
  have same : SpellLandPreservation.board (TurnCleanup.seatAt r player).board.val =
      SpellLandPreservation.board (TurnCleanup.seatAt g player).board.val := by
    cases player
    · exact preserved 0
    · exact preserved 1
  constructor
  · rw [← lengths,← lengths,same]
  · rw [← ready_lengths,← ready_lengths,same]

theorem program {g r spell program failed}
    (cards : ∀ p ∈ InteractionLandDamage.board g, p.card.val < 46)
    (unique : (InteractionIdentity.ids g).Nodup) (supported : spell.card.val < 46)
    (ability : (Mana.facts spell.card).ability = .Spell program)
    (effect : SpellProgram.Executed g r spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed) :
    Counts g r ∧ r.mana = g.mana := by
  constructor
  · exact land_counts (SpellLandPreservation.executed cards unique supported ability effect)
  · have frame := (SpellConservation.executed g r spell program _ _ failed effect).1
    rw [frame]

/-- Resolving one top object consumes no additional mana. Creature entry and
state-based creature deaths preserve both players' land budgets. -/
theorem resolved {decks g r} (h : DeploymentInvariant.Inv decks g)
    (effect : InteractionPassEffect.Resolved g r) : Counts g r ∧ r.mana = g.mana := by
  obtain ⟨rest,spell,result,stack,resolution,frame⟩ := effect
  have nonland : ¬TwoDeck.land spell.card.val := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,support,_⟩
    exact (support (spell.card.val,TwoDeck.player spell.controller)
      (List.mem_map.mpr ⟨spell,by rw [← stack]; simp,rfl⟩)).2
  have resources : Counts (InteractionStack.popped g rest) result ∧
      result.mana = (InteractionStack.popped g rest).mana := by
    rcases resolution with creature_case | damage | program_case
    · exact creature nonland creature_case.2.2
    · obtain ⟨first,second,after,pruned,ability,damage,removed,rfl⟩ := damage
      have a := effects damage
      have b := post removed
      have c := finish pruned
      exact ⟨(a.1.trans b.1).trans c.1,c.2.trans (b.2.trans a.2)⟩
    · obtain ⟨programValue,after,failed,pruned,ability,executed,removed,rfl⟩ := program_case
      have domain := CombatSnapshot.domain h
      have cards : ∀ p ∈ InteractionLandDamage.board (InteractionStack.popped g rest), p.card.val < 46 := by
        intro p hp
        rcases List.mem_append.mp hp with one | two
        · exact domain.cards .One p one
        · exact domain.cards .Two p two
      have unique : (InteractionIdentity.ids (InteractionStack.popped g rest)).Nodup := by
        simpa [InteractionIdentity.ids,InteractionStack.popped,TwoDeck.abstract,TwoDeck.boardIds,
          TwoDeck.seat,TwoDeck.permanent,TwoDeck.atPlayer,List.map_map,Function.comp_def] using h.valid.2.1
      have supported := InteractionInventory.stack_supported _ g (InteractionInventoryBridge.conserved h) spell
        (by rw [← stack]; simp)
      have a := program cards unique supported ability executed
      have facts := SpellProgramFacts.executed _ after spell programValue _ _ failed supported ability executed
      have after_cards : ∀ i : Fin 2, ∀ p ∈ after.seats.val[i.val].board.val, p.card.val < 46 := by
        intro i p hp
        obtain ⟨old,member,origin⟩ := facts.origins i p hp
        have bound : old.card.val < 46 := by
          fin_cases i
          · exact cards old (List.mem_append_left _ member)
          · exact cards old (List.mem_append_right _ member)
        rw [← origin.1.2.1]
        exact bound
      have b := land_counts (SpellLandPreservation.post removed after_cards)
      have post_frame := (SpellPostFacts.post after pruned spell removed).frame
      have c : Counts pruned (SpellProgram.finish pruned spell.controller failed) ∧
          (SpellProgram.finish pruned spell.controller failed).mana = pruned.mana := by
        unfold SpellProgram.finish
        dsimp only
        split <;> exact ⟨fun _ => ⟨rfl,rfl⟩,rfl⟩
      exact ⟨(a.1.trans b).trans c.1,c.2.trans ((congrArg Game.mana post_frame).trans a.2)⟩
  rw [frame]
  exact resources

theorem trace {decks g r} (h : DeploymentInvariant.Inv decks g)
    (effect : InteractionPassEffect.Resolved g r) (p : Player) :
    ManaTrace.Expanded (Projection g p) [] (Projection r p) := by
  have resources := resolved h effect
  have counts := resources.1 p
  have mana : InteractionResources.pool r p = InteractionResources.pool g p := by
    unfold InteractionResources.pool
    rw [resources.2]
  unfold Projection boardAt
  rw [counts.1,counts.2,mana]
  exact .nil _

end InteractionResourceResolution
