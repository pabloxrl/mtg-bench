import InteractionResourceActivation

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
      have flags := congrArg (List.map fun p : TwoDeck.Permanent => p.card == 0 || p.card == 7 || p.card == 19) shape
      simp only [List.map_map,Function.comp_def,InteractionEffectFrames.shape,TwoDeck.permanent] at flags
      exact flags
    · apply ready_flags
      have flags := congrArg (List.map fun p : TwoDeck.Permanent =>
        (p.card == 0 || p.card == 7 || p.card == 19) && !p.tapped) shape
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
  have flag : (spell.card.val == 0 || spell.card.val == 7 || spell.card.val == 19) = false := by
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
    rcases resolution with creature_case | damage
    · exact creature nonland creature_case.2
    · obtain ⟨first,second,after,pruned,ability,damage,removed,rfl⟩ := damage
      have a := effects damage
      have b := post removed
      have c := finish pruned
      exact ⟨(a.1.trans b.1).trans c.1,c.2.trans (b.2.trans a.2)⟩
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
