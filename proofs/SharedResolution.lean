import SharedProgram
import ActivatedResolution

open Aeneas Aeneas.Std mtg_engine
namespace SharedResolution
open OpeningTransition OpeningActions SpellProgram

set_option maxHeartbeats 800000 in
/-- Expanded extracted resolver composition retains the full captured state from
    lethal removal. Whole-game readiness must discharge these explicit effect
    and postprocessing contracts. -/
theorem ordinary (g after : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none)
    (ready : SharedTargets.Ready g) (failed : Bool)
    (he : effects g spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) = .ok (after,failed))
    (hg : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < Usize.max)
    (grave : alloc.vec.Vec cards.Card)
    (hgrave : grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card])
    (cleared pruned : Game)
    (hpost :
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      let zero := Array.repeat 240#usize false
      triggers.Game.remove_lethal_with_triggers {after with seats := seated} zero =
        .ok cleared ∧
        Game.surviving_combat cleared = .ok pruned) :
    spells.Game.resolve_program g spell program ⦃ r => r = finish pruned spell.controller failed ⦄ := by
  unfold spells.Game.resolve_program
  step with SharedTargets.slot_refines g program spell.targets .First ready as ⟨first,hfirst⟩
  step with SharedTargets.slot_refines g program spell.targets .Second ready as ⟨second,hsecond⟩
  subst first
  subst second
  cases hchoices : program.targets <;> simp only [bind_ok]
  all_goals
    have he' := he
    simp only [effects,SpellProgram.sequence,hchoices,bind_ok] at he'
    erw [he']
    simp only [bind_ok]
    simp only [ordinary, core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    rw [player_index_exact]
    simp only [bind_ok]
    have ha := actor_index_bound spell.controller
    simp only [bind_tc_eq, Std.bind_assoc]
    step with Array.index_mut_usize_spec after.seats (actorIndex spell.controller) (by simpa using ha) as ⟨selected,hs,hback⟩
    rcases selected with ⟨seat,back⟩
    dsimp only at hs hback
    have hseat : seat = TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) := by
      cases hp : spell.controller <;> simpa [actorIndex,TwoDeck.atPlayer,TwoDeck.player,hp] using hs
    rw [hseat]
    step as ⟨actual,hactual⟩
    have same : actual = grave := (alloc.vec.Vec.eq_iff _ _).mpr (hactual.trans hgrave.symm)
    simp only [same,hback]
    obtain ⟨hremove,hp⟩ := hpost
    rw [hremove]
    simp only [bind_ok]
    rw [hp]
    simp only [bind_ok]
    step as ⟨s0,hs0⟩
    rw [hs0]
    have one : (if pruned.seats.val[0].life = 0#u16 then Result.ok true
        else if failed then Player.Insts.CoreCmpPartialEqPlayer.eq spell.controller .One
        else .ok false) = .ok (loses pruned spell.controller .One failed) := by
      cases hc : spell.controller <;> cases failed <;>
        by_cases hz : pruned.seats.val[0].life = 0#u16 <;>
        simp [hz,loses,TwoDeck.atPlayer,TwoDeck.player,InteractionPriority.player_eq,InteractionPriority.same]
    erw [one]
    simp only [bind_ok]
    step as ⟨s1,hs1⟩
    rw [hs1]
    have two : (if pruned.seats.val[1].life = 0#u16 then Result.ok true
        else if failed then Player.Insts.CoreCmpPartialEqPlayer.eq spell.controller .Two
        else .ok false) = .ok (loses pruned spell.controller .Two failed) := by
      cases hc : spell.controller <;> cases failed <;>
        by_cases hz : pruned.seats.val[1].life = 0#u16 <;>
        simp [hz,loses,TwoDeck.atPlayer,TwoDeck.player,InteractionPriority.player_eq,InteractionPriority.same]
    erw [two]
    simp only [bind_ok]
    cases h0z : loses pruned spell.controller .One failed <;>
      cases h1z : loses pruned spell.controller .Two failed <;> cases failed <;>
      simp [finish,h0z,h1z]


set_option maxHeartbeats 800000 in
/-- Expanded extracted resolver composition retains the full captured state from
    lethal removal. Whole-game readiness must discharge these explicit effect
    and postprocessing contracts. -/
theorem ability (g after : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source, program))
    (ready : SharedTargets.Ready g) (failed : Bool)
    (he : effects g spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) = .ok (after,failed))
    (cleared pruned : Game)
    (hpost :
      let zero := Array.repeat 240#usize false
      triggers.Game.remove_lethal_with_triggers after zero = .ok cleared ∧
        Game.surviving_combat cleared = .ok pruned) :
    spells.Game.resolve_program g spell program ⦃ r => r = finish pruned spell.controller failed ⦄ := by
  unfold spells.Game.resolve_program
  step with SharedTargets.slot_refines g program spell.targets .First ready as ⟨first,hfirst⟩
  step with SharedTargets.slot_refines g program spell.targets .Second ready as ⟨second,hsecond⟩
  subst first
  subst second
  cases hchoices : program.targets <;> simp only [bind_ok]
  all_goals
    have he' := he
    simp only [SpellProgram.effects,SpellProgram.sequence,hchoices,bind_ok] at he'
    erw [he']
    simp only [bind_ok]
    simp only [payload, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_ok]
    obtain ⟨hremove,hp⟩ := hpost
    change WP.spec (do let cleared ← triggers.Game.remove_lethal_with_triggers after (Array.repeat 240#usize false); _) _
    rw [hremove]
    simp only [bind_ok]
    rw [hp]
    simp only [bind_ok]
    step as ⟨s0,hs0⟩
    rw [hs0]
    have one : (if pruned.seats.val[0].life = 0#u16 then Result.ok true
        else if failed then Player.Insts.CoreCmpPartialEqPlayer.eq spell.controller .One
        else .ok false) = .ok (loses pruned spell.controller .One failed) := by
      cases hc : spell.controller <;> cases failed <;>
        by_cases hz : pruned.seats.val[0].life = 0#u16 <;>
        simp [hz,loses,TwoDeck.atPlayer,TwoDeck.player,InteractionPriority.player_eq,InteractionPriority.same]
    erw [one]
    simp only [bind_ok]
    step as ⟨s1,hs1⟩
    rw [hs1]
    have two : (if pruned.seats.val[1].life = 0#u16 then Result.ok true
        else if failed then Player.Insts.CoreCmpPartialEqPlayer.eq spell.controller .Two
        else .ok false) = .ok (loses pruned spell.controller .Two failed) := by
      cases hc : spell.controller <;> cases failed <;>
        by_cases hz : pruned.seats.val[1].life = 0#u16 <;>
        simp [hz,loses,TwoDeck.atPlayer,TwoDeck.player,InteractionPriority.player_eq,InteractionPriority.same]
    erw [two]
    simp only [bind_ok]
    cases h0z : loses pruned spell.controller .One failed <;>
      cases h1z : loses pruned spell.controller .Two failed <;> cases failed <;>
      simp [finish,h0z,h1z]



#print axioms ordinary
#print axioms ability
end SharedResolution
