import ActivatedCombatDamage

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatState
open AdvancedResolve AdvancedConservation

theorem core (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedTightPriority.Domain decks g) (effect : Effect g r) :
    ActivatedInvariant.Domain decks r := by
  have before := domain.live.combat.turn.state.core
  have frame := AdvancedEffectFacts.frame effect
  have stack : r.stack = g.stack := by rw [frame]
  have protocol : InteractionInvariant.Protocol r := by
    rw [frame]
    exact ⟨before.structural.protocol.active,before.structural.protocol.owner⟩
  have temporary := ActivatedCombatResources.temporary decks g r domain effect
  have tight := ActivatedCombatDamage.tight decks g r domain effect
  have lands := ActivatedCombatDamage.lands_zero decks g r domain effect
  have basic := AdvancedPreservation.effect_basic_domain effect
    (ActivatedCombatArithmetic.accumulation decks g domain.live)
  have plain : LegacyPlain.Plain r := by
    constructor <;> intro i p hp <;> fin_cases i
    · exact basic.physical .One p hp
    · exact basic.physical .Two p hp
    · exact (basic.counters .One p hp).le
    · exact (basic.counters .Two p hp).le
  refine ⟨⟨ActivatedCombatConservation.inventory decks g r before.structural.inventory effect,
    ActivatedCombatConservation.identities g r before.structural.identities effect,
    ActivatedCombatConservation.allocation g r before.structural.allocation effect,
    by simpa only [stack] using before.structural.payload,protocol,by rw [frame]; exact before.structural.triggers_empty,before.structural.legacy⟩,?_,
    ActivatedCombatPotential.preserves g r before.potential effect,
    ActivatedCombatResources.preserves g r before.resource effect,plain⟩
  intro i p hp
  have stats := temporary i p hp
  have damage := tight i p hp
  refine ⟨?_,by omega,lands i p hp⟩
  simp only [SpellTemporaryBounds.Stats] at stats ⊢
  omega

theorem turn (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none) (effect : Effect g r) :
    ActivatedTurnDomain.Domain decks r := by
  have frame := AdvancedEffectFacts.frame effect
  have combat : r.combat = g.combat := by rw [frame]
  refine ⟨⟨core decks g r domain effect,?_⟩,
    ActivatedCombatPotential.clock g r domain.live.combat.turn.clock live effect⟩
  exact ⟨by simpa only [combat] using domain.live.combat.turn.state.geometry.combat,
    by simpa only [combat] using domain.live.combat.turn.state.geometry.blockers⟩

theorem seat_keys (s m r : Seat) (damage : Array U16 240#usize) (dt : Array Bool 240#usize)
    (marked : Marked s m damage) (killed : Killed m r dt) :
    (r.board.val.map SpellObjects.key).Sublist (s.board.val.map SpellObjects.key) := by
  have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => (p.id,p.card))) marked.board
  have same : m.board.val.map SpellObjects.key = s.board.val.map SpellObjects.key := by
    change (m.board.val.map (fun p => (p.id.val,p.card.val))) = (s.board.val.map (fun p => (p.id.val,p.card.val)))
    simpa only [List.map_map,Function.comp_def,TwoDeck.permanent,CombatMark.marked,SpellObjects.key] using mapped
  rw [killed.board,← same]
  exact List.filter_sublist.map SpellObjects.key

theorem retained (g r : Game) (effect : Effect g r) : SpellObjects.Retained g r := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,ho0,ho1,state⟩ := effect
  have one := seat_keys _ _ _ _ _ hm0 ho0
  have two := seat_keys _ _ _ _ _ hm1 ho1
  have board0 := (hurt_properties g al dl .One).1
  have board1 := (hurt_properties g al dl .Two).1
  simp only [TwoDeck.player] at board0 board1
  rw [board0] at one
  rw [board1] at two
  intro i
  fin_cases i
  · simpa [state,seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using one
  · simpa [state,seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using two

#print axioms core
#print axioms turn
#print axioms retained
end ActivatedCombatState
