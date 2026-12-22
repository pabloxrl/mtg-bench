import ActivatedResolverDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAllocations

/-- Response windows have not begun damage assignment. Pruning rebuilds
    allocation vectors with zeros before the next damage step. -/
def Zero (g : Game) : Prop := ∀ c ∈ g.combat.val.map TwoDeck.combat,
  c.assignedPlayer = 0 ∧ c.assigned.sum = 0

theorem empty (g : Game) (h : g.combat.val = []) : Zero g := by
  simp [Zero,h]

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Zero g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h => empty g h.combat

theorem bounds (g : Game) (zero : Zero g) : ActivatedResolverDomain.Allocations g := by
  intro c member
  have h := zero (TwoDeck.combat c) (List.mem_map.mpr ⟨c,member,rfl⟩)
  simp only [TwoDeck.combat] at h
  simp only [CombatAllocation.total,h.1,h.2,Nat.zero_add]
  exact ⟨by decide,Nat.zero_le _⟩

theorem pruned (g r : Game) (cs : List Combat)
    (shape : r.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries g cs) : Zero r := by
  intro c member
  rw [shape] at member
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp member
  simp [AdvancedSurvivors.entry]

theorem ability_post (g r : Game) (post : ActivatedPost.Post g r) : Zero r := by
  obtain ⟨s0,s1,_,_,_,shape⟩ := post
  exact pruned (ActivatedPost.cleared g s0 s1) r g.combat.val shape

theorem ordinary_post (g r : Game) (spell : StackSpell) (post : SpellPost.Post g spell r) : Zero r := by
  obtain ⟨grave,s0,s1,_,_,_,_,shape⟩ := post
  exact pruned (SpellPost.cleared g spell grave s0 s1) r g.combat.val shape

theorem frame (g r : Game) (zero : Zero g) (combat : r.combat = g.combat) : Zero r := by
  simpa only [Zero,combat] using zero

theorem appended (g r : Game) (zero : Zero g) (id : U8)
    (combat : r.combat.val = g.combat.val ++ [CombatAPI.newCombat id]) : Zero r := by
  intro c member
  rw [combat,List.map_append] at member
  rcases List.mem_append.mp member with old | new
  · exact zero c old
  · simp only [List.map_cons,List.map_nil,List.mem_singleton] at new
    rw [new]
    simp [CombatAPI.newCombat,TwoDeck.combat,alloc.vec.Vec.new]

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (zero : Zero g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ ActivatedTightPriority.Domain decks r.2 ∧ Zero r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedTightMenu.announces decks g domain priority live action member notpass)
    (ActivatedPriorityActions.accepted_nonpass decks g domain.live.combat.turn.state.core priority live action member notpass))
  exact fun r h => ⟨h.1.1,h.1.2,frame g r.2 zero h.2.2.2.combat⟩

/-- Installing an assignment whose total fits the selected attacker preserves
    the two allocation budgets; actual legal-menu proofs must supply the bounds. -/
theorem assigned (g : Game) (valid : ActivatedResolverDomain.Allocations g)
    (index : Usize) (c : Combat) (amounts : alloc.vec.Vec U16) (face : U16)
    (total : face.val + CombatAllocation.total amounts.val ≤ 23)
    (source : face.val + CombatAllocation.total amounts.val ≤ AdvancedBudget.potential g g.active c.attacker) :
    ActivatedResolverDomain.Allocations {g with combat := g.combat.set index {c with assigned := amounts,assigned_player := face}} := by
  intro entry member
  simp only [alloc.vec.Vec.set_val_eq] at member
  rcases List.mem_or_eq_of_mem_set member with old | new
  · exact valid entry old
  · rw [new]
    exact ⟨total,source⟩

#print axioms assigned
#print axioms announces
#print axioms initialized
#print axioms bounds
#print axioms pruned
#print axioms ability_post
#print axioms ordinary_post
#print axioms appended
end ActivatedAllocations
