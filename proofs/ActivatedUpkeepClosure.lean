import ActivatedDrawExtras

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedUpkeepClosure
open ActivatedWindowFrames ActivatedWindowExtras InteractionDraw

def extras (decks : Player → cards.Deck) (g : Game) (domain : ActivatedResponseDomain.Domain decks g) : Extras g :=
  ⟨domain.state.live.combat.combat,domain.state.live.life,domain.state.tight,domain.zero⟩

@[step] theorem upkeep_extras (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Extras r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions Extras live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r player valid => ⟨ActivatedCombatPost.same r {r with actor := player}
      valid.combat rfl rfl rfl,valid.life,valid.tight,valid.zero⟩)
  intro pool zero
  let before : Game := {cleared g pool with priority_point := none}
  have beforeExtras : Extras before := by
    apply framed decks g before domain live rfl rfl (Or.inl rfl)
    simp [before,cleared,AdvancedClock.windowCeiling,AdvancedClock.ceiling,point]
  change Game.advance_priority_window (cleared g pool) ⦃ r => Extras r ⦄
  by_cases first : g.turn = 1#u16
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte,WP.spec_ok]
    simpa only [before,cleared,phase,first] using beforeExtras
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
    change (do
      let drawn ← Game.draw_for_turn before
      if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
      ⦃ r => Extras r ⦄
    have total := ActivatedInventory.seat_total decks g structural.inventory g.active
    have hand : (activeSeat before).hand.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.length ≤ 40
      omega
    have library : (activeSeat before).library.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.length ≤ 40
      omega
    step with TurnDraw.draws before hand library as ⟨drawn,effect⟩
    have result := ActivatedDrawExtras.draw before drawn beforeExtras live phase rfl effect
    have drawnPhase : drawn.phase = .Main1 := by
      rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
    have drawnPoint : drawn.priority_point = none := by
      rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
    split
    · rename_i alive
      apply ActivatedDrawExtras.opened drawn result _ drawnPhase drawnPoint
      simpa using alive
    · simpa only [WP.spec_ok] using result

@[step] theorem upkeep (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedTurnWindows.upkeep decks g domain.state.live.combat.turn live phase point member passed empty)
    (upkeep_extras decks g domain live phase point member passed empty))
  exact fun r h => ⟨h.1.1,combine decks r.2 h.1.2 h.2.2⟩

#print axioms upkeep
end ActivatedUpkeepClosure
