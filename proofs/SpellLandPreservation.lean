import SpellPhysical
import SpellProgramFacts
import SpellPostFacts
import InteractionLandMenu
import InteractionLandDamage

open Aeneas Aeneas.Std mtg_engine
namespace SpellLandPreservation
noncomputable section
local instance : DecidablePred TwoDeck.land := fun _ => Classical.propDecidable _

/-- Ordered immutable land identities and their availability; colors remain
    recoverable from the immutable card, rather than a scalar source count. -/
def board (ps : List Permanent) : List (Nat × Bool × Bool) :=
  (ps.filter (fun p => decide (TwoDeck.land p.card.val))).map (fun p => (p.card.val,p.tapped,p.token.isNone))

def Preserved (g r : Game) : Prop :=
  ∀ i : Fin 2, board r.seats.val[i.val].board.val = board g.seats.val[i.val].board.val

theorem legal_creature {g filter id}
    (cards : ∀ p ∈ InteractionLandDamage.board g, p.card.val < 52)
    (legal : SpellTargets.legal g filter (.Creature id) = true) :
    InteractionTargets.legal g (.Creature id) = true := by
  have allowed (p : Permanent) (hp : p ∈ InteractionLandDamage.board g)
      (ha : SpellTargets.allowed filter p = true) : InteractionTargets.creature p = true := by
    have hl : (!SpellTargets.permanentLand p) = true := by
      simp only [SpellTargets.allowed,Bool.and_eq_true] at ha
      exact ha.1
    have same := Result.ok_injective ((SpellTargets.land_refines p.card (cards p hp)).symm.trans
      (Mana.catalog_land_refines p.card (cards p hp)))
    simp only [SpellTargets.permanentLand] at hl
    simp only [same] at hl
    simpa [InteractionTargets.creature,TwoDeck.land] using hl
  unfold SpellTargets.legal SpellTargets.found at legal
  change ((g.seats.val[0].board.val.find? (fun p => p.id == id)).orElse
    (fun _ => g.seats.val[1].board.val.find? (fun p => p.id == id))).any (SpellTargets.allowed filter) = true at legal
  change (match g.seats.val[0].board.val.find? (fun p => p.id == id) with
    | some p => InteractionTargets.creature p
    | none => match g.seats.val[1].board.val.find? (fun p => p.id == id) with
      | some p => InteractionTargets.creature p
      | none => false) = true
  cases first : g.seats.val[0].board.val.find? (fun p => p.id == id) with
  | some p =>
    simp only [first,Option.orElse_some,Option.any_some] at legal
    simp only [first]
    exact allowed p (List.mem_append_left _ (List.mem_of_find?_eq_some first)) legal
  | none =>
    simp only [first,Option.orElse_none] at legal ⊢
    cases second : g.seats.val[1].board.val.find? (fun p => p.id == id) with
    | none => simp [second] at legal
    | some p =>
      simp only [second,Option.any_some] at legal
      simp only [second]
      exact allowed p (List.mem_append_right _ (List.mem_of_find?_eq_some second)) legal

theorem retained (ps : List Permanent) (id : U8)
    (safe : ∀ p ∈ ps, TwoDeck.land p.card.val → p.id ≠ id) :
    board (SpellDestroy.retained id ps) = board ps := by
  unfold board SpellDestroy.retained
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  by_cases land : TwoDeck.land p.card.val
  · simp [land,safe p hp land]
  · simp [land]

theorem destroy {g r id} (effect : SpellDestroy.Destroyed g id r)
    (safe : ∀ p ∈ InteractionLandDamage.board g, TwoDeck.land p.card.val → p.id ≠ id) :
    Preserved g r := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := effect
  have b0 := retained g.seats.val[0].board.val id
    (fun p hp => safe p (List.mem_append_left _ hp))
  have b1 := retained g.seats.val[1].board.val id
    (fun p hp => safe p (List.mem_append_right _ hp))
  intro i
  fin_cases i <;> simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.2,h1.2,b0,b1]

theorem modified_board {before after : alloc.vec.Vec Permanent} {change : spells.Modification} {id : U8}
    (effect : SpellModify.BoardResult before after change id) : board after.val = board before.val := by
  let project (p : TwoDeck.Permanent) := if TwoDeck.land p.card then [(p.card,p.tapped,p.token.isNone)] else []
  have same := congrArg (List.flatMap project) effect
  have modify : ∀ p : Permanent, project (if p.id = id then SpellModify.changed change p else TwoDeck.permanent p) = project (TwoDeck.permanent p) := by
    intro p
    split <;> rfl
  simp only [List.flatMap_map,Function.comp_def,modify] at same
  have reduce (ps : List Permanent) :
      List.flatMap (fun p => project (TwoDeck.permanent p)) ps = board ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      by_cases hl : TwoDeck.land p.card.val <;>
        simpa [project,TwoDeck.permanent,board,hl] using ih
  simpa only [reduce] using same


theorem modify {g r id change} (effect : SpellModify.ModifiedGame g r change id) : Preserved g r := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := effect
  have b0 := modified_board h0
  have b1 := modified_board h1
  intro i
  fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,b0,b1]

theorem draw {g r spell amount failed}
    (effect : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed r) :
    Preserved g r := by
  obtain ⟨seat,state,rfl⟩ := effect
  have same := state.2.2.2.2.2.1
  intro i
  fin_cases i <;> cases controller : spell.controller <;>
    simp [OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,controller,same]

theorem selected_legal {g spell program id}
    (chosen : SpellInstruction.selected spell .First
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) = some (.Creature id)) :
    ∃ filter, SpellTargets.legal g filter (.Creature id) = true := by
  simp only [SpellInstruction.selected,SpellInstruction.enabled] at chosen
  by_cases enabled : SpellTargets.slotLegal g program spell.targets .First = true
  · simp only [enabled,↓reduceIte] at chosen
    unfold SpellTargets.slotLegal at enabled
    rw [chosen] at enabled
    cases filter : SpellTargets.filterFor program.targets .First with
    | none => simp [filter] at enabled
    | some f => exact ⟨f,by simpa [filter] using enabled⟩
  · simp [enabled] at chosen

theorem instruction {g r spell program failed}
    (cards : ∀ p ∈ InteractionLandDamage.board g, p.card.val < 52)
    (physical : ∀ p ∈ InteractionLandDamage.board g, p.token = none)
    (unique : (InteractionIdentity.ids g).Nodup)
    (selected : SpellProgramFacts.Selected program.first)
    (effect : SpellInstruction.Effect g spell program.first
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed r) : Preserved g r := by
  cases instruction : program.first with
  | Damage source slot quantity => cases quantity; simp [instruction,SpellProgramFacts.Selected] at selected
  | AddCounters slot quantity => cases quantity; simp [instruction,SpellProgramFacts.Selected] at selected
  | CreateTokens binding definition quantity => cases quantity; simp [instruction,SpellProgramFacts.Selected] at selected
  | Draw binding quantity =>
    cases binding; cases quantity
    exact draw (by simpa only [instruction,SpellInstruction.Effect] using effect)
  | Destroy slot =>
    cases slot <;> simp only [instruction,SpellProgramFacts.Selected] at selected
    simp only [instruction,SpellInstruction.Effect] at effect
    cases chosen : SpellInstruction.selected spell .First
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) with
    | none => simp only [chosen] at effect; rw [effect.2]; exact fun _ => rfl
    | some target =>
      cases target with
      | Player player => simp only [chosen] at effect; rw [effect.2]; exact fun _ => rfl
      | Creature id =>
        obtain ⟨filter,legal⟩ := selected_legal chosen
        exact destroy (by simpa only [chosen] using effect.2)
          (InteractionLandDamage.land_not_target physical unique (legal_creature cards legal))
  | Modify slot change =>
    cases slot <;> simp only [instruction,SpellProgramFacts.Selected] at selected
    simp only [instruction,SpellInstruction.Effect] at effect
    cases chosen : SpellInstruction.selected spell .First
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) with
    | none => simp only [chosen] at effect; rw [effect.2]; exact fun _ => rfl
    | some target =>
      cases target with
      | Player player => simp only [chosen] at effect; rw [effect.2]; exact fun _ => rfl
      | Creature id => exact modify (by simpa only [chosen] using effect.2)

theorem executed {g r spell program failed}
    (cards : ∀ p ∈ InteractionLandDamage.board g, p.card.val < 52)
    (physical : ∀ p ∈ InteractionLandDamage.board g, p.token = none)
    (unique : (InteractionIdentity.ids g).Nodup)
    (supported : spell.card.val < 52)
    (ability : (Mana.facts spell.card).ability = .Spell program)
    (effect : SpellProgram.Executed g r spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed) : Preserved g r := by
  have selected := SpellProgramFacts.selected spell.card supported program ability
  unfold SpellProgram.Executed at effect
  split at effect
  · obtain ⟨middle,failedHead,head,tail⟩ := effect
    simp only [selected.1] at tail
    rw [tail.1]
    exact instruction cards physical unique selected.2 head
  · rw [effect.1]; exact fun _ => rfl


theorem survivors (ps : List Permanent) (dt : Array Bool 240#usize)
    (cards : ∀ p ∈ ps, p.card.val < 52) (physical : ∀ p ∈ ps, p.token = none) : board (SpellStateBased.survivors dt ps) = board ps := by
  unfold board SpellStateBased.survivors AdvancedDeaths.survivors
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  by_cases land : TwoDeck.land p.card.val
  · have same := Result.ok_injective ((SpellTargets.land_refines p.card (cards p hp)).symm.trans
      (Mana.catalog_land_refines p.card (cards p hp)))
    have base : SpellTargets.land (Mana.facts p.card).card_type = true := by
      rw [same]; simpa only [TwoDeck.land,decide_eq_true_eq] using land
    simp [SpellStateBased.dead,AdvancedDeaths.dead,SpellTargets.permanentLand,physical p hp,base,TwoDeck.land] at land ⊢
    tauto
  · simp [land]

theorem post {g r spell} (effect : SpellPost.Post g spell r)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (physical : SpellPhysical.Physical g) : Preserved g r := by
  obtain ⟨grave,s0,s1,hg,h0,h1,frame,combat⟩ := effect
  have cards0 : ∀ p ∈ (SpellPost.seated g spell grave).val[0].board.val, p.card.val < 52 := by
    cases controller : spell.controller <;>
      simpa [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] using cards 0
  have cards1 : ∀ p ∈ (SpellPost.seated g spell grave).val[1].board.val, p.card.val < 52 := by
    cases controller : spell.controller <;>
      simpa [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] using cards 1
  have physical0 : ∀ p ∈ (SpellPost.seated g spell grave).val[0].board.val, p.token = none := by
    cases controller : spell.controller <;>
      simpa [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] using physical 0
  have physical1 : ∀ p ∈ (SpellPost.seated g spell grave).val[1].board.val, p.token = none := by
    cases controller : spell.controller <;>
      simpa [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] using physical 1
  have b0 := congrArg board h0.2.2.2.2
  have b1 := congrArg board h1.2.2.2.2
  rw [survivors _ _ cards0 physical0] at b0
  rw [survivors _ _ cards1 physical1] at b1
  intro i
  rw [frame]
  fin_cases i <;> cases controller : spell.controller <;>
    simp [SpellPost.cleared,SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller] at b0 b1 ⊢
  all_goals assumption

end
end SpellLandPreservation
