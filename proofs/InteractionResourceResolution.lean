import InteractionResourceActivation
import SpellLandPreservation

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResourceResolution
open ManaGame

/-- Damage changes neither land identity nor its tapped flag. -/
theorem frames {g r} (frame : InteractionEffectFrames.Frames g r) :
    Counts g r ∧ r.mana = g.mana := by
  constructor
  · intro p
    have shape := (frame.2 p).2
    constructor
    · apply lands_flags
      have flags := congrArg (List.map fun p : TwoDeck.Permanent => p.token.isNone && (p.card == 0 || p.card == 7 || p.card == 19 || p.card == 37)) shape
      simp only [List.map_map,Function.comp_def,InteractionEffectFrames.shape,TwoDeck.permanent] at flags
      exact flags
    · apply ready_flags
      have flags := congrArg (List.map fun p : TwoDeck.Permanent =>
        p.token.isNone && (p.card == 0 || p.card == 7 || p.card == 19 || p.card == 37) && !p.tapped) shape
      simp only [List.map_map,Function.comp_def,InteractionEffectFrames.shape,TwoDeck.permanent] at flags
      exact flags
  · rw [frame.1.1]

theorem effects {g r targets first second} (h : InteractionEffects.Effects g targets first second r) :
    Counts g r ∧ r.mana = g.mana := frames (InteractionEffectFrames.effects h)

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
  have lengths (ps : List Permanent) : ((SpellLandPreservation.board ps).filter (fun p => p.2.2)).length = lands ps := by
    simp only [SpellLandPreservation.board,List.filter_map,List.length_map,List.filter_filter,lands]
    congr 1
    apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    simp [land,TwoDeck.land,or_assoc,and_comm]
  have ready_lengths (ps : List Permanent) :
      ((SpellLandPreservation.board ps).filter (fun p => p.2.2 && !p.2.1)).length = ready ps := by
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
    (cards : ∀ p ∈ InteractionLandDamage.board g, p.card.val < 52)
    (physical : ∀ p ∈ InteractionLandDamage.board g, p.token = none)
    (unique : (InteractionIdentity.ids g).Nodup) (supported : spell.card.val < 52)
    (ability : (Mana.facts spell.card).ability = .Spell program)
    (effect : SpellProgram.Executed g r spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed) :
    Counts g r ∧ r.mana = g.mana := by
  constructor
  · exact land_counts (SpellLandPreservation.executed cards physical unique supported ability effect)
  · have frame := (SpellConservation.executed g r spell program _ _ failed effect).1
    rw [frame]

theorem damage_frame (g r : Game) (target : Target) (amount : U16)
    (he : SpellDamage.Effect g target amount r) : InteractionEffects.Frame g r := by
  cases target with
  | Player player =>
    obtain ⟨life, hl, hr⟩ := he
    subst r
    refine ⟨rfl, ?_⟩
    intro i
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    cases player <;> rcases hi with hi | hi <;>
      simp [TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, hi]
  | Creature id =>
    simp only [SpellDamage.Effect] at he
    split at he
    · obtain ⟨s0, s1, hr, h0, h1⟩ := he
      subst r
      refine ⟨rfl, ?_⟩
      intro i
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi with hi | hi
      · simpa [Array.set_val_eq, hi] using And.intro h0.2.1 (And.intro h0.2.2.1 h0.2.2.2.1)
      · simpa [Array.set_val_eq, hi] using And.intro h1.2.1 (And.intro h1.2.2.1 h1.2.2.2.1)
    · subst r
      exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem damage_frames {g r target amount} (effect : SpellDamage.Effect g target amount r) : InteractionEffectFrames.Frames g r := by
  refine ⟨damage_frame g r target amount effect,?_⟩
  intro p
  cases target with
  | Player player =>
    obtain ⟨life,value,rfl⟩ := effect
    cases player <;> cases p <;>
      simp [InteractionEffectFrames.SeatFrame,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] at value ⊢
    all_goals omega
  | Creature id =>
    simp only [SpellDamage.Effect] at effect
    split at effect
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      cases p
      · simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using InteractionEffectFrames.seat_frame h0
      · simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using InteractionEffectFrames.seat_frame h1
    · subst r
      exact ⟨Nat.le_refl _,rfl⟩

theorem ability_program {g r spell program failed}
    (selected : ActivatedRegistry.SelectedProgram program)
    (effect : SpellProgram.Executed g r spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed) :
    Counts g r ∧ r.mana = g.mana := by
  have mana := (SpellConservation.executed g r spell program _ _ failed effect).1
  refine ⟨?_,by rw [mana]⟩
  unfold SpellProgram.Executed at effect
  split at effect
  · obtain ⟨middle,failedHead,head,tail⟩ := effect
    simp only [selected.1] at tail
    rw [tail.1]
    rcases selected.2 with ⟨targets,damage⟩ | ⟨targets,draw⟩
    · simp only [damage,SpellInstruction.Effect] at head
      split at head
      · rw [head.2]; exact fun _ => ⟨rfl,rfl⟩
      · exact (frames (damage_frames head.2)).1
    · have kept : SpellLandPreservation.Preserved g middle :=
        SpellLandPreservation.draw (by simpa only [draw,SpellInstruction.Effect] using head)
      exact land_counts kept
  · rw [effect.1]; exact fun _ => ⟨rfl,rfl⟩

theorem ability_post {g r} (effect : ActivatedPost.Post g r)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (physical : SpellPhysical.Physical g) :
    Counts g r ∧ r.mana = g.mana := by
  obtain ⟨s0,s1,h0,h1,frame,combat⟩ := effect
  refine ⟨land_counts ?_,by rw [frame]; rfl⟩
  have b0 := congrArg SpellLandPreservation.board h0.2.2.2.2
  have b1 := congrArg SpellLandPreservation.board h1.2.2.2.2
  have keep0 := SpellLandPreservation.survivors _ (Array.repeat 240#usize false) (cards 0) (physical 0)
  change SpellLandPreservation.board (SpellStateBased.survivors _ g.seats.val[0].board.val) = _ at keep0
  rw [keep0] at b0
  have keep1 := SpellLandPreservation.survivors _ (Array.repeat 240#usize false) (cards 1) (physical 1)
  change SpellLandPreservation.board (SpellStateBased.survivors _ g.seats.val[1].board.val) = _ at keep1
  rw [keep1] at b1
  intro i
  rw [frame]
  fin_cases i <;> simpa [ActivatedPost.cleared,Array.set_val_eq] using (by first | exact b0 | exact b1)

theorem program_finish (g : Game) (controller : Player) (failed : Bool) :
    Counts g (SpellProgram.finish g controller failed) ∧ (SpellProgram.finish g controller failed).mana = g.mana := by
  unfold SpellProgram.finish
  dsimp only
  split_ifs <;> exact ⟨fun _ => ⟨rfl,rfl⟩,rfl⟩

theorem retained_cards {g r} (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (retained : SpellObjects.Retained g r) :
    ∀ i : Fin 2, ∀ p ∈ r.seats.val[i.val].board.val, p.card.val < 52 := by
  intro i p hp
  have key := (retained i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩)
  obtain ⟨old,member,same⟩ := List.mem_map.mp key
  have card : old.card.val = p.card.val := congrArg Prod.snd same
  rw [← card]
  exact cards i old member

/-- Resolving one top object consumes no additional mana. The ordinary-card
    condition is tracked independently from captured ability payloads. -/
theorem resolved {decks g r} (h : ActivatedInvariant.Domain decks g)
    (ordinary : ∀ spell ∈ g.stack.val, spell.ability = none → ¬TwoDeck.land spell.card.val)
    (effect : ActivatedPassEffect.Resolved g r) : Counts g r ∧ r.mana = g.mana := by
  obtain ⟨rest,spell,result,stack,resolution,frame⟩ := effect
  have member : spell ∈ g.stack.val := by rw [← stack]; simp
  have cards : ∀ i : Fin 2, ∀ p ∈ (InteractionStack.popped g rest).seats.val[i.val].board.val, p.card.val < 52 :=
    by
      intro i p hp
      fin_cases i
      · exact ActivatedAttack.board_cards decks g h.structural.inventory h.structural.legacy .One p hp
      · exact ActivatedAttack.board_cards decks g h.structural.inventory h.structural.legacy .Two p hp
  have flatCards : ∀ p ∈ InteractionLandDamage.board (InteractionStack.popped g rest), p.card.val < 52 := by
    intro p hp
    rcases List.mem_append.mp hp with one | two
    · exact cards 0 p one
    · exact cards 1 p two
  have unique : (InteractionIdentity.ids (InteractionStack.popped g rest)).Nodup := h.structural.identities.unique
  have physical : ∀ p ∈ InteractionLandDamage.board (InteractionStack.popped g rest), p.token = none := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h.plain.1 0 p hp
    · exact h.plain.1 1 p hp
  have resources : Counts (InteractionStack.popped g rest) result ∧
      result.mana = (InteractionStack.popped g rest).mana := by
    cases payload : spell.ability with
    | some captured =>
      obtain ⟨source,program⟩ := captured
      obtain ⟨registered,ability,definition,programEffect⟩ := h.structural.payload spell member source program payload
      have selected := ActivatedRegistry.program_shape spell.card registered ability program definition programEffect
      simp only [ActivatedResolveEffect.Effect,payload] at resolution
      obtain ⟨after,pruned,failed,executed,removed,rfl⟩ := resolution
      have a := ability_program selected executed
      have b := ability_post removed (retained_cards cards (SpellObjects.executed _ after spell program _ _ failed
        (ActivatedRegistry.no_allocation program selected) executed))
        (SpellPhysical.preserved (InteractionStack.popped g rest) after spell program _ _ failed (ActivatedRegistry.no_allocation program selected) h.plain.1 executed)
      have c := program_finish pruned spell.controller failed
      exact ⟨(a.1.trans b.1).trans c.1,c.2.trans (b.2.trans a.2)⟩
    | none =>
      simp only [ActivatedResolveEffect.Effect,payload] at resolution
      rcases resolution with creature_case | damage | program_case
      · exact creature (ordinary spell member payload) creature_case.2.2
      · obtain ⟨first,second,after,pruned,ability,damage,removed,rfl⟩ := damage
        have a := effects damage
        have b := post removed
        have c := finish pruned
        exact ⟨(a.1.trans b.1).trans c.1,c.2.trans (b.2.trans a.2)⟩
      · obtain ⟨programValue,after,pruned,failed,ability,executed,removed,rfl⟩ := program_case
        have supported := ActivatedOrdinaryBoundary.registered decks g spell h.structural.inventory member payload h.structural.legacy
        have a := program flatCards physical unique supported ability executed
        have after_cards := retained_cards cards (SpellObjects.executed _ after spell programValue _ _ failed (SpellNoAllocation.ordinary spell.card supported programValue ability) executed)
        have after_physical := SpellPhysical.preserved (InteractionStack.popped g rest) after spell programValue _ _ failed
          (SpellNoAllocation.ordinary spell.card supported programValue ability) h.plain.1 executed
        have b := land_counts (SpellLandPreservation.post removed after_cards after_physical)
        have post_frame := (SpellPostFacts.post after pruned spell removed).frame
        have c := program_finish pruned spell.controller failed
        exact ⟨(a.1.trans b).trans c.1,c.2.trans ((congrArg Game.mana post_frame).trans a.2)⟩
  rw [frame]
  exact resources

theorem trace {decks g r} (h : ActivatedInvariant.Domain decks g)
    (ordinary : ∀ spell ∈ g.stack.val, spell.ability = none → ¬TwoDeck.land spell.card.val)
    (effect : ActivatedPassEffect.Resolved g r) (p : Player) :
    ManaTrace.Expanded (Projection g p) [] (Projection r p) := by
  have resources := resolved h ordinary effect
  have counts := resources.1 p
  have mana : InteractionResources.pool r p = InteractionResources.pool g p := by
    unfold InteractionResources.pool
    rw [resources.2]
  unfold Projection boardAt
  rw [counts.1,counts.2,mana]
  exact .nil _

#print axioms resolved
end InteractionResourceResolution
