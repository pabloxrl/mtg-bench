import ActivatedGameDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedWindowFrames

/-- An empty-stack boundary may change phase, actor and combat records while
    retaining physical zones and clearing both mana pools. -/
theorem reset (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedGameDomain.Domain decks g) (empty : g.stack.val = [])
    (seats : r.seats = g.seats) (nextId : r.next_id = g.next_id) (stack : r.stack = g.stack)
    (triggers : r.triggers = g.triggers)
    (protocol : InteractionInvariant.Protocol r) (geometry : ActivatedGeometry.Bounded r)
    (mana : ∀ i : Fin 2, InteractionMana.amounts r.mana.val[i.val] = List.replicate 6 0) :
    ActivatedGameDomain.Domain decks r := by
  have inventory : ActivatedInventory.Conserved decks r := by
    intro p
    simpa only [ActivatedInventory.inventory,seats,stack] using domain.core.structural.inventory p
  refine ⟨⟨⟨inventory,?_,?_,?_,protocol,by rw [triggers]; exact domain.core.structural.triggers_empty,domain.core.structural.legacy⟩,?_,
    ActivatedPotential.reset decks r inventory (by rw [stack]; exact empty) mana,?_,?_⟩,geometry⟩
  · have ids : InteractionIdentity.ids r = InteractionIdentity.ids g := by simp only [InteractionIdentity.ids,seats]
    exact ⟨by simpa only [ids,nextId] using domain.core.structural.identities.below,
      by simpa only [ids] using domain.core.structural.identities.unique⟩
  · simpa only [InteractionObjectBudget.Budget,InteractionObjectBudget.used,seats,nextId] using domain.core.structural.allocation
  · rw [stack]; exact domain.core.structural.payload
  · intro i
    simpa only [seats] using domain.core.bounds i
  · exact SpellResourceAllocation.seats_eq g r domain.core.resource seats
  · simpa only [LegacyPlain.Plain,SpellPhysical.Physical,SpellCounterBound.Bounded,seats] using domain.core.plain

def cleared (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with
    actor := g.active, mana := Array.repeat 2#usize pool,
    priority := {g.priority with holder := g.priority.active,passed := false}}

theorem cleared_pools (g : Game) (pool : interaction.ManaPool)
    (zero : InteractionMana.amounts pool = List.replicate 6 0) :
    ∀ i : Fin 2, InteractionMana.amounts (cleared g pool).mana.val[i.val] = List.replicate 6 0 := by
  intro i
  fin_cases i <;> simp [cleared,Array.repeat,zero]

@[step] theorem advances (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedGameDomain.Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  apply InteractionPass.advances g actions (ActivatedGameDomain.Domain decks) live actual
    (by simpa only [order] using member) (domain.core.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.core.structural.triggers_empty)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedGameDomain.Domain decks r ⦄
  rcases window with point | point | point | point
  · simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
    apply reset decks g _ domain empty
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨domain.core.structural.protocol.active,fun _ => domain.core.structural.protocol.active⟩
    · exact ⟨domain.geometry.combat,domain.geometry.blockers⟩
    · exact cleared_pools g pool zero
  · simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
    apply reset decks g _ domain empty
    · rfl
    · rfl
    · rfl
    · rfl
    · refine ⟨domain.core.structural.protocol.active,?_⟩
      intro hasPriority
      simp [InteractionInvariant.HasPriority] at hasPriority
    · exact ⟨domain.geometry.combat,domain.geometry.blockers⟩
    · exact cleared_pools g pool zero
  · simp only [Game.advance_priority_window,cleared,point,Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
    apply reset decks g _ domain empty
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨rfl,fun _ => rfl⟩
    · exact ⟨domain.geometry.combat,domain.geometry.blockers⟩
    · exact cleared_pools g pool zero
  · simp only [Game.advance_priority_window,cleared,point,Game.finish_combat,WP.spec_ok]
    apply reset decks g _ domain empty
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨domain.core.structural.protocol.active,fun _ => domain.core.structural.protocol.active⟩
    · constructor <;> simp [alloc.vec.Vec.new,alloc.vec.Vec.length]
    · exact cleared_pools g pool zero

#print axioms reset
#print axioms advances
end ActivatedWindowFrames
