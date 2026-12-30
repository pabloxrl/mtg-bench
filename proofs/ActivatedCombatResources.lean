import ActivatedCombatConservation

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatResources
open SpellResource AdvancedResolve

def stats (p : Permanent) : Int × Int := (p.temporary.power.val,p.temporary.toughness.val)

theorem seat_stats (s marked after : Seat) (damage : Array U16 240#usize) (dt : Array Bool 240#usize)
    (hm : Marked s marked damage) (hk : Killed marked after dt) :
    (after.board.val.map ActivatedCombatResources.stats).Sublist (s.board.val.map ActivatedCombatResources.stats) := by
  have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => (p.temporaryPower,p.temporaryToughness))) hm.board
  have same : marked.board.val.map ActivatedCombatResources.stats = s.board.val.map ActivatedCombatResources.stats := by
    change (marked.board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val))) =
      (s.board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)))
    simpa only [List.map_map,Function.comp_def,TwoDeck.permanent,CombatMark.marked] using mapped
  rw [hk.board,← same]
  exact List.filter_sublist.map ActivatedCombatResources.stats

theorem effect_stats (g r : Game) (effect : Effect g r) :
    ((objects r).map ActivatedCombatResources.stats).Sublist ((objects g).map ActivatedCombatResources.stats) := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,ho0,ho1,state⟩ := effect
  have one := seat_stats _ _ _ _ _ hm0 ho0
  have two := seat_stats _ _ _ _ _ hm1 ho1
  have board0 := (hurt_properties g al dl .One).1
  have board1 := (hurt_properties g al dl .Two).1
  simp only [TwoDeck.player] at board0 board1
  rw [board0] at one
  rw [board1] at two
  simpa [objects,state,seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.map_append] using one.append two

theorem grave_credit (g r : Game) (effect : Effect g r) : graveCredit g ≤ graveCredit r := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,ho0,ho1,state⟩ := effect
  have grave0 := (hurt_properties g al dl .One).2
  have grave1 := (hurt_properties g al dl .Two).2
  simp only [TwoDeck.player] at grave0 grave1
  have eq0 := ho0.graveyard
  have eq1 := ho1.graveyard
  rw [hm0.graveyard,grave0] at eq0
  rw [hm1.graveyard,grave1] at eq1
  simp [graveCredit,state,seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,eq0,eq1,credits,List.map_append,List.sum_append]
  omega

theorem preserves (g r : Game) (budget : Budget g) (effect : Effect g r) : Budget r := by
  have sub := effect_stats g r effect
  have grave := grave_credit g r effect
  have positive : ∀ s ∈ (objects g).map ActivatedCombatResources.stats, 0 ≤ s.1 ∧ 0 ≤ s.2 := by
    intro s member
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
    exact budget.nonnegative p hp
  have power := SpellResource.sum_sublist _ _ Prod.fst sub (fun s hs => (positive s hs).1)
  have tough := SpellResource.sum_sublist _ _ Prod.snd sub (fun s hs => (positive s hs).2)
  have oldPower := budget.power
  have oldTough := budget.toughness
  simp only [List.map_map,Function.comp_def,ActivatedCombatResources.stats] at power tough
  refine ⟨?_,?_,?_⟩
  · intro p member
    exact positive (ActivatedCombatResources.stats p) (sub.subset (List.mem_map.mpr ⟨p,member,rfl⟩))
  · unfold SpellResource.power at oldPower ⊢
    omega
  · unfold SpellResource.toughness at oldTough ⊢
    omega

theorem temporary (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedTightPriority.Domain decks g) (effect : Effect g r) :
    SpellTemporaryBounds.Bounded 18 r :=
  ActivatedResource.bounded decks r
    (ActivatedCombatConservation.inventory decks g r domain.live.combat.turn.state.core.structural.inventory effect)
    (preserves g r domain.live.combat.turn.state.core.resource effect)

#print axioms temporary
#print axioms seat_stats
#print axioms effect_stats
#print axioms grave_credit
#print axioms preserves
end ActivatedCombatResources
