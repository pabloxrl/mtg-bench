import SpellProgram

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResolution
open OpeningTransition OpeningActions SpellProgram

/-- Resolution uses the captured program independently of the source zone. -/
theorem dispatch (g : Game) (spell : StackSpell) (source : U8) (program : spells.Program)
    (payload : spell.ability = some (source, program)) :
    Game.resolve_spell g spell = spells.Game.resolve_program g spell program := by
  simp [Game.resolve_spell, payload]

set_option maxHeartbeats 800000 in
/-- Exact composition of the extracted resolver. The premises here expose the
    effects and postprocessing contracts; reachable-state composition must
    discharge them rather than assuming successful runtime execution. -/
theorem resolves (g after : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source, program))
    (ready : SpellTargets.Ready g) (failed : Bool)
    (he : effects g spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) = .ok (after,failed))
    (cleared0 cleared1 : Seat) (pruned : Game)
    (hpost :
      let seated := after.seats
      let zero := Array.repeat 80#usize false
      let both := (seated.set 0#usize cleared0).set 1#usize cleared1
      Seat.remove_lethal seated.val[0] zero = .ok cleared0 ∧
        Seat.remove_lethal (seated.set 0#usize cleared0).val[1] zero = .ok cleared1 ∧
        Game.surviving_combat {after with seats := both} = .ok pruned) :
    spells.Game.resolve_program g spell program ⦃ r => r = finish pruned spell.controller failed ⦄ := by
  unfold spells.Game.resolve_program
  step with SpellTargets.slot_refines g program spell.targets .First ready as ⟨first,hfirst⟩
  step with SpellTargets.slot_refines g program spell.targets .Second ready as ⟨second,hsecond⟩
  subst first
  subst second
  cases hchoices : program.targets <;> simp only [bind_ok]
  all_goals
    have he' := he
    simp only [SpellProgram.effects,SpellProgram.sequence,hchoices,bind_ok] at he'
    erw [he']
    simp only [bind_ok]
    simp only [payload, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_ok]
    obtain ⟨h0,h1,hp⟩ := hpost
    step as ⟨s0,back0,hs0,hback0⟩
    rw [hs0,h0]
    simp only [bind_ok,hback0]
    step as ⟨s1,back1,hs1,hback1⟩
    rw [hs1,h1]
    simp only [bind_ok,hback1]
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


#print axioms dispatch
#print axioms resolves
end ActivatedResolution
