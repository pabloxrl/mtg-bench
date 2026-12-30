import SharedOrdinaryPost

open Aeneas Aeneas.Std mtg_engine
namespace SharedGeometry

/-- Capacity conditions concern recorded combat membership. They do not
    require a declared blocker to remain untapped after paying a tap cost. -/
structure Bounded (g : Game) : Prop where
  combat : g.combat.length ≤ 240
  blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Bounded g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  have empty := h.combat
  constructor
  · simp [alloc.vec.Vec.length,empty]
  · intro c hc
    simp [empty] at hc

theorem pruned (g r : Game) (bounded : Bounded g)
    (state : Game) (shape : r.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries state g.combat.val) :
    Bounded r := by
  constructor
  · have size := congrArg List.length shape
    have bound := List.length_filter_le (fun c => AdvancedSurvivors.live state state.active c.attacker) g.combat.val
    simp only [List.length_map,AdvancedSurvivors.entries,List.length_map] at size
    change r.combat.val.length ≤ 240
    have old : g.combat.val.length ≤ 240 := bounded.combat
    omega
  · intro c hc
    have member : TwoDeck.combat c ∈ AdvancedSurvivors.entries state g.combat.val := by
      rw [← shape]
      exact List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨old,present,eq⟩ := List.mem_map.mp member
    have was := (List.mem_filter.mp present).1
    have blocks := congrArg TwoDeck.Combat.blockers eq
    have bound := List.length_filter_le (AdvancedSurvivors.live state (Foundation.other state.active)) old.blockers.val
    have length := congrArg List.length blocks
    simp only [AdvancedSurvivors.entry,AdvancedSurvivors.Blockers,TwoDeck.combat,List.length_map] at length
    have before : old.blockers.val.length ≤ 240 := bounded.blockers old was
    change c.blockers.val.length ≤ 240
    omega

theorem cleanup (g r : Game) (bounded : Bounded g) (post : SharedCleanup.Post g r) : Bounded r := by
  obtain ⟨cleared,removed,frame,shape⟩ := post
  exact pruned g r bounded cleared shape

theorem ordinary (g r : Game) (spell : StackSpell) (bounded : Bounded g)
    (post : SharedOrdinaryPost.Post g spell r) : Bounded r := by
  obtain ⟨grave,added,post⟩ := post
  exact cleanup {g with seats := SpellPost.seated g spell grave} r ⟨bounded.combat,bounded.blockers⟩ post

#print axioms initialized
#print axioms pruned
#print axioms cleanup
#print axioms ordinary
end SharedGeometry
