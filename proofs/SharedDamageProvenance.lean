import SharedDamagePost
import SharedObjectCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageProvenance

structure Bundle (g : Game) : Prop where
  board : SharedBoardRegistry.Registered g
  pending : SharedTriggerRegistry.Pending g
  payloads : SharedPayload.Supported g.stack.val
  origins : TokenOriginFrames.Valid g

theorem damage (g after : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount after) (before : Bundle g) : Bundle after := by
  have retained := SpellObjects.damage g after target amount effect
  have frame := (SpellConservation.damage g after target amount effect).1
  refine ⟨?_,?_,?_,?_⟩
  · intro i p member
    obtain ⟨old,oldMember,same⟩ := List.mem_map.mp ((retained i).subset (List.mem_map.mpr ⟨p,member,rfl⟩))
    have card := congrArg Prod.snd same
    change old.card.val = p.card.val at card
    rw [← card]
    exact before.board i old oldMember
  · rw [frame]; exact before.pending
  · rw [frame]; exact before.payloads
  · exact TokenOriginFrames.retained g after before.origins (TokenOriginFrames.damage g after target amount effect)

theorem effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) (before : Bundle g) : Bundle after := by
  cases targets with
  | None => subst after; exact before
  | One target => exact damage g after target first effect before
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact damage middle after b second two (damage g middle a first one before)

theorem post (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) (before : Bundle g) : Bundle pruned :=
  ⟨SharedRegisteredProgram.ordinary_cleanup g pruned spell effect before.board,
    SharedPendingProgram.ordinary_cleanup g pruned spell effect before.pending before.board,
    SharedPayloadProgram.ordinary_cleanup g pruned spell effect before.payloads,
    TokenOriginProgram.ordinary_cleanup g pruned spell effect before.origins⟩

@[step] theorem resolves (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (first second : U16) (ordinary : spell.ability = none) (registered : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Damage first second)
    (top : g.stack.val = rest.val ++ [spell]) (before : Bundle g)
    (domain : SharedDamagePost.Composition (InteractionStack.popped g rest) spell first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Bundle r ⦄ := by
  apply WP.spec_mono (SharedDamagePost.resolves _ spell first second ordinary registered definition domain)
  rintro r ⟨after,pruned,effect,cleanup,state⟩
  have popped : Bundle (InteractionStack.popped g rest) :=
    ⟨before.board,before.pending,SharedPayload.popped g.stack.val rest.val spell before.payloads top,before.origins⟩
  have result := post after pruned spell cleanup (effects _ after spell.targets first second effect popped)
  rw [state]
  unfold InteractionDamageResolution.finish
  split_ifs <;> exact ⟨result.board,result.pending,result.payloads,result.origins⟩

#print axioms resolves
end SharedDamageProvenance
