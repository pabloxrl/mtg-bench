import ActivatedStackFrames
import Composition
import InteractionTiming

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedStackTyping

/-- Physical stack objects are cast nonland cards. Captured abilities have a
    separate payload and never count as a second physical copy of their source. -/
def Valid (g : Game) : Prop := ∀ spell ∈ g.stack.val, spell.ability = none → ¬TwoDeck.land spell.card.val

theorem same {g r} (h : Valid g) (eq : r.stack = g.stack) : Valid r := by
  intro spell member payload
  rw [eq] at member
  exact h spell member payload

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Valid g := by
  simp [Valid,h.stack]

def NewSpell (g : Game) : Action → Prop
  | .CastPaid i _ | .CastTargeted i _ _ => ¬TwoDeck.land (DeploymentAPI.seat g).hand.val[i.val]!.val
  | _ => True

theorem cast {g r i payment targets} (h : Valid g)
    (card : ¬TwoDeck.land (DeploymentAPI.seat g).hand.val[i.val]!.val)
    (effect : ActivatedPriorityEffect.Cast g i payment targets r) : Valid r := by
  obtain ⟨hand,stack,next,_,_,_,cards,rfl⟩ := effect
  intro spell member payload
  change spell ∈ stack.val at member
  rw [cards] at member
  rcases List.mem_append.mp member with member | member
  · exact h spell member payload
  · simp only [List.mem_singleton] at member
    subst spell
    exact card

theorem activation {g r id payment targets} (h : Valid g)
    (effect : ActivatedAnnounceEffect.Effect g id payment targets r) : Valid r := by
  obtain ⟨p,ability,paid,index,stack,_,_,_,_,_,_,result,rfl⟩ := effect
  intro spell member payload
  change spell ∈ stack.val at member
  cases kind : ability.effect with
  | Mana color amount =>
    simp only [ActivatedExecution.StackResult,kind] at result
    rw [result] at member
    exact h spell member payload
  | Program program =>
    simp only [ActivatedExecution.StackResult,kind] at result
    rw [result] at member
    rcases List.mem_append.mp member with member | member
    · exact h spell member payload
    · simp only [List.mem_singleton] at member
      subst spell
      contradiction

theorem passes {g r} (h : Valid g) (effect : ActivatedPassEffect.Effect g r) : Valid r := by
  unfold ActivatedPassEffect.Effect at effect
  split at effect
  · split at effect
    · obtain ⟨pool,_,effect⟩ := effect
      apply same h
      have kept := ActivatedStackFrames.boundary effect
      exact kept
    · obtain ⟨rest,spell,result,stack,resolves,rfl⟩ := effect
      have kept := ActivatedStackFrames.effect _ _ spell resolves
      intro entry member payload
      change entry ∈ result.stack.val at member
      change result.stack = rest at kept
      rw [kept] at member
      exact h entry (by rw [← stack]; exact List.mem_append_left _ member) payload
  · rw [effect]; exact h

theorem advance_opening (g : Game) : (Mulligan.advanceGame g).stack = g.stack := by
  unfold Mulligan.advanceGame
  split_ifs <;> rfl

theorem declaration {g r m} (effect : OpeningTransition.DeclarationEffect g m r) : r.stack = g.stack := by
  unfold OpeningTransition.DeclarationEffect at effect
  dsimp only at effect
  split at effect
  · rw [effect]; rfl
  · obtain ⟨ss,rr,kk,mm,bb,_,rfl⟩ := effect
    exact advance_opening _

theorem effects {g r a} (h : Valid g) (card : NewSpell g a)
    (effect : Composition.Effect g a r) : Valid r := by
  cases a with
  | PlaceTrigger _ _ | RemoveUnplaceableTrigger _ => exact False.elim effect
  | CastPaid i payment => exact cast h card effect
  | CastTargeted i payment targets => exact cast h card effect
  | Activate id payment targets => exact activation h effect
  | Pass => exact passes h effect
  | Keep | Mulligan => exact same h (declaration effect.1)
  | Bottom i =>
    obtain ⟨hand,library,b,_,_,_,rfl⟩ := effect
    exact same h (advance_opening _)
  | PlayLand i =>
    obtain ⟨_,_,hand,board,next,_,_,_,rfl⟩ := effect
    exact h
  | ActivateMana id =>
    obtain ⟨n,source,next,_,_,_,_,rfl⟩ := effect
    exact h
  | Attack id =>
    obtain ⟨n,p,board,combat,_,_,_,_,_,rfl⟩ := effect
    exact h
  | Block blocker attacker =>
    obtain ⟨n,c,blockers,assigned,combat,_,_,_,_,_,_,rfl⟩ := effect
    exact h
  | FinishAttacks | FinishBlocks | Concede => rw [effect]; exact h
  | Assign attacker blocker =>
    obtain ⟨i,k,c,v,_,_,_,_,_,step⟩ := effect
    have kept := ActivatedStackFrames.transition step
    exact same h kept
  | AssignPlayer attacker =>
    obtain ⟨i,c,v,_,_,_,_,step⟩ := effect
    have kept := ActivatedStackFrames.transition step
    exact same h kept
  | Discard i =>
    obtain ⟨hand,grave,_,_,effect⟩ := effect
    have kept := ActivatedStackFrames.cleanup effect
    exact same h kept

theorem eligible_nonland {card timing} (eligible : InteractionCastTiming.eligible card timing = true) : ¬TwoDeck.land card.val := by
  intro land
  have choices : card = 0#usize ∨ card = 7#usize ∨ card = 19#usize ∨ card = 37#usize := by
    rcases land with land | land | land | land <;> scalar_tac
  rcases choices with rfl | rfl | rfl | rfl <;>
    simp [InteractionCastTiming.eligible,Mana.facts,Mana.catalog,cards.CATALOG] at eligible

theorem selected {decks g actions a} (h : ActivatedGlobal.Inv decks g)
    (menu : InterfaceMenu.Menu g actions) (member : a ∈ actions) : NewSpell g a := by
  have live : g.outcome = none := by
    cases outcome : g.outcome with
    | none => rfl
    | some result => simp [InterfaceMenu.Menu,outcome] at menu; subst actions; simp at member
  have selected (action : Action) (isSpell : InteractionCastSelection.IsSpell action)
      (listed : action ∈ actions) : InteractionHandCastMenu.HandAction
      (InteractionActivation.seat g).hand.val (InteractionActivation.pool g)
      (InteractionGameCastMenu.sorcery g) (InteractionTargetPool.targets g)
      (InteractionActivation.seat g).hand.length action := by
    have priority : InteractionInvariant.HasPriority g := by
      cases action <;> simp only [InteractionCastSelection.IsSpell] at isSpell
      all_goals try contradiction
      all_goals exact InteractionTiming.choice_priority (by trivial) menu listed
    have core := (h live).state.live.combat.turn.state.core
    obtain ⟨available,actual,specified⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total decks g h)
    have checked := SpellLegalMenu.from_physical_inventory (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority
    rw [actual,WP.spec_ok] at checked
    have offered : action ∈ SpellLegalMenu.menu g := by
      rw [← checked.2,← InterfaceMenu.unique menu specified]
      exact listed
    exact InteractionCastSelection.expanded_member_spell g action isSpell
      (ActivatedMenuMembership.member (ActivatedGlobal.playerDecks decks) g core.structural.inventory core.structural.legacy action offered)
  cases a <;> try trivial
  case CastPaid i payment =>
    have eligible := (InteractionCastSelection.paid _ _ _ _ _ i payment (selected _ trivial member)).2.1
    exact eligible_nonland eligible
  case CastTargeted i payment targets =>
    have eligible := (InteractionCastSelection.targeted _ _ _ _ _ i payment targets (selected _ trivial member)).2.1
    exact eligible_nonland eligible

#print axioms effects
#print axioms selected
end ActivatedStackTyping
