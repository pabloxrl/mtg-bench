import ActivatedCombatResources

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatPotential
open AdvancedResolve ActivatedPotential

theorem seat_credits (s marked after : Seat) (damage : Array U16 240#usize) (dt : Array Bool 240#usize)
    (hm : Marked s marked damage) (hk : Killed marked after dt) :
    (after.board.val.map (fun p => credit p.tapped)).sum ≤ (s.board.val.map (fun p => credit p.tapped)).sum := by
  have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => credit p.tapped)) hm.board
  have same : marked.board.val.map (fun p => credit p.tapped) = s.board.val.map (fun p => credit p.tapped) := by
    simpa only [List.map_map,Function.comp_def,TwoDeck.permanent,CombatMark.marked] using mapped
  rw [hk.board,← same]
  exact (List.filter_sublist.map (fun p : Permanent => credit p.tapped)).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem seat_unspent (s marked after : Seat) (damage : Array U16 240#usize) (dt : Array Bool 240#usize)
    (hm : Marked s marked damage) (hk : Killed marked after dt) : unspent after ≤ unspent s := by
  have credits := seat_credits s marked after damage dt hm hk
  simp only [unspent,hk.hand,hm.hand,hk.library,hm.library]
  omega

theorem unspent (g r : Game) (effect : Effect g r) (player : Player) :
    ActivatedPotential.unspent (seatAt r player) ≤ ActivatedPotential.unspent (seatAt g player) := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,ho0,ho1,state⟩ := effect
  have one := seat_unspent _ _ _ _ _ hm0 ho0
  have two := seat_unspent _ _ _ _ _ hm1 ho1
  cases active : g.active <;> cases player <;>
    simp [state,seatAt,TwoDeck.atPlayer,TwoDeck.player,hurtSeats,credited,idx,active,
      Foundation.other,Array.set_val_eq,ActivatedPotential.unspent] at one two ⊢
  all_goals assumption

theorem preserves (g r : Game) (budget : Budget g) (effect : Effect g r) : Budget r := by
  have one := unspent g r effect .One
  have two := unspent g r effect .Two
  have frame := AdvancedEffectFacts.frame effect
  have stack : r.stack = g.stack := by rw [frame]
  have mana : r.mana = g.mana := by rw [frame]
  simp only [Budget,potential,stack,mana] at budget ⊢
  simp only [seatAt,TwoDeck.atPlayer,TwoDeck.player] at one two
  change ActivatedPotential.unspent r.seats.val[0] ≤ ActivatedPotential.unspent g.seats.val[0] at one
  change ActivatedPotential.unspent r.seats.val[1] ≤ ActivatedPotential.unspent g.seats.val[1] at two
  omega

theorem libraries (g r : Game) (effect : Effect g r) :
    ∀ i : Fin 2, r.seats.val[i.val].library = g.seats.val[i.val].library := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,ho0,ho1,state⟩ := effect
  intro i
  fin_cases i <;> cases active : g.active <;>
    simp [state,ho0.library,ho1.library,hm0.library,hm1.library,hurtSeats,credited,idx,
      seatAt,TwoDeck.atPlayer,TwoDeck.player,active,Foundation.other,Array.set_val_eq]

theorem clock (g r : Game) (bound : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (effect : Effect g r) : ActivatedDrawClock.Bounded r := by
  have frame := AdvancedEffectFacts.frame effect
  apply ActivatedLibraryFrames.clock g r bound live
  exact ⟨by rw [frame],by rw [frame],fun i => by rw [libraries g r effect i]⟩

#print axioms seat_credits
#print axioms unspent
#print axioms preserves
#print axioms libraries
#print axioms clock
end ActivatedCombatPotential
