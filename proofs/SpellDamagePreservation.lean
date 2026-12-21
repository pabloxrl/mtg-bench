import InteractionResolutionFrames
import SpellResourceAllocation
import SpellBoardTypes

open Aeneas Aeneas.Std mtg_engine
namespace SpellDamagePreservation

/-- Damage changes marks and life; it neither grants nor consumes temporary
    characteristic credit. -/
theorem effects {g r targets first second} (h : SpellResource.Budget g)
    (effect : InteractionEffects.Effects g targets first second r) : SpellResource.Budget r := by
  have frame := InteractionEffectFrames.effects effect
  apply SpellResourceAllocation.statistics_eq g r h
  · have one := congrArg (List.map (fun p : TwoDeck.Permanent => (p.temporaryPower,p.temporaryToughness))) (frame.2 .One).2
    have two := congrArg (List.map (fun p : TwoDeck.Permanent => (p.temporaryPower,p.temporaryToughness))) (frame.2 .Two).2
    simp only [List.map_map,Function.comp_def,InteractionEffectFrames.shape,TwoDeck.permanent,
      TwoDeck.atPlayer,TwoDeck.player] at one two
    change (r.seats.val[0].board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val))) =
      g.seats.val[0].board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) at one
    change (r.seats.val[1].board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val))) =
      g.seats.val[1].board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) at two
    simp only [SpellResource.objects,List.map_append]
    rw [one,two]
  · have one := (frame.1.2 0).2.2
    have two := (frame.1.2 1).2.2
    change r.seats.val[0].graveyard = g.seats.val[0].graveyard at one
    change r.seats.val[1].graveyard = g.seats.val[1].graveyard at two
    simp only [SpellResource.graveCredit,one,two]

theorem post {g r spell} (h : SpellResource.Budget g)
    (effect : InteractionResolutionState.Post g spell r) : SpellResource.Budget r := by
  have frame := InteractionResolutionFrames.post effect
  have sub : (SpellResource.objects r).Sublist (SpellResource.objects g) :=
    ((frame.2 .One).2.2.2).append ((frame.2 .Two).2.2.2)
  have grave : SpellResource.graveCredit g ≤ SpellResource.graveCredit r := by
    obtain ⟨grave,s0,s1,hg,h0,h1,hr,hc⟩ := effect
    rw [hr]
    cases a : spell.controller <;>
      simp [SpellResource.graveCredit,SpellResource.credits,InteractionResolutionState.cleared,
        InteractionResolutionState.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,
        Array.set_val_eq,a,h0.2.2.2.1,h1.2.2.2.1,hg]
    all_goals omega
  have growth := SpellResourcePost.removed g r h.nonnegative sub grave
  exact ⟨growth.nonnegative,by have a := growth.power; have b := h.power; omega,
    by have a := growth.toughness; have b := h.toughness; omega⟩

theorem permanents {g r targets first second spell after} (h : SpellBoardTypes.Valid g)
    (effect : InteractionEffects.Effects g targets first second after)
    (post : InteractionResolutionState.Post after spell r) : SpellBoardTypes.Valid r := by
  intro i q hq
  have origins := InteractionResolutionFrames.origin effect post
  fin_cases i
  · obtain ⟨p,hp,same⟩ := origins .One q hq
    have card := congrArg TwoDeck.Permanent.card same
    change p.card.val = q.card.val at card
    rw [← card]
    exact h 0 p hp
  · obtain ⟨p,hp,same⟩ := origins .Two q hq
    have card := congrArg TwoDeck.Permanent.card same
    change p.card.val = q.card.val at card
    rw [← card]
    exact h 1 p hp

end SpellDamagePreservation
