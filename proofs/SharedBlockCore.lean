import SharedBlockAPI
import SharedTurnCore
import SharedExactFrame
import SharedCombatMembership

open Aeneas Aeneas.Std mtg_engine
namespace SharedBlockCore

theorem domain (decks : Player → cards.Deck) (g : Game) (before : SharedTurnCore.Core decks g)
    (membership : SharedCombatMembership.Valid g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (combat : g.combat.length ≤ 240)
    (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240 ∧ c.assigned.length ≤ 240)
    (pending : g.triggers.pending.val = []) : SharedBlockAPI.BlockDomain g := by
  have boards := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have board (player : Player) : (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.length ≤ 240 := by
    cases player
    · exact boards 0
    · exact boards 1
  have cards (player : Player) : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val, p.card.val < 60 := by
    cases player
    · exact before.board 0
    · exact before.board 1
  have flying : SharedFlyingLegality.Domain g := by
    refine ⟨board g.active,cards g.active,InteractionIdentity.board_unique g before.resources.1 g.active,?_⟩
    intro c hc
    obtain ⟨p,hp,id,kind⟩ := membership.attackerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    exact ⟨p,hp,UScalar.eq_of_val_eq id⟩
  exact ⟨flying,point,phase,live,board g.actor,cards g.actor,combat,blockers,pending⟩

@[step] theorem applies (decks : Player → cards.Deck) (g : Game) (before : SharedTurnCore.Core decks g)
    (ready : SharedBlockAPI.BlockDomain g) (blocker attacker : U8)
    (member : Action.Block blocker attacker ∈ SharedBlockAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ SharedTurnCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedBlockAPI.block g ready blocker attacker member)
  rintro r ⟨ok,index,c,blockers,assigned,combat,hi,selected,identity,hb,ha,hc,state⟩
  rw [state]
  exact ⟨ok,⟨⟨⟨SharedExactFrame.preserves decks g _ before.toExact rfl rfl rfl rfl,before.spending⟩,
    ⟨before.protocol.active,before.protocol.pending,before.protocol.triggerActor,before.protocol.ordinary⟩,
    before.clock⟩,before.typed,before.drawClock⟩⟩

#print axioms domain
#print axioms applies
end SharedBlockCore
