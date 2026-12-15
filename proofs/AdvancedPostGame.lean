import AdvancedGameDomain
import AdvancedEffectFacts
import CombatAfterState
import AdvancedBoundary

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedPostGame
open AdvancedResolve AdvancedClock CombatInvariant

theorem finish_effect {decks g r} (h : Inv decks g) (hp : g.phase = .Damage)
    (ho : g.outcome = none) (he : Effect g r) (hl : LifeValid (finish r)) :
    Inv decks (finish r) := by
  have hd := AdvancedGameDomain.domain h hp
  have hf := effect_frames he
  have htmin : 1 ≤ (finish r).turn.val := by simpa [finish,hf.1] using hd.turn_min
  have htmax : (finish r).turn.val ≤ 83 := by simpa [finish,hf.1] using hd.turn_max
  have hlife := life_domain (finish r) hl htmin htmax
  have hs := AdvancedEffectFacts.seats_valid he hd.toResolve
    (fun p => h.valid.1 (TwoDeck.player p)) hlife hd.lands_outside
  have hi0 := AdvancedEffectFacts.ids he .One
  have hi1 := AdvancedEffectFacts.ids he .Two
  have ha : g.actor = g.active := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h14,_,_,_,_,_,_,_⟩
    have he := (h14 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
      (by simp [TwoDeck.abstract,TwoDeck.phase,hp])).2
    have hn : TwoDeck.player g.actor = TwoDeck.player g.active := by
      simpa [TwoDeck.abstract,TwoDeck.phase,hp] using he
    cases ha : g.actor <;> cases hb : g.active <;> simp_all [TwoDeck.player]
  have hactive : (seatAt g g.active).life.val ≤ (seatAt r g.active).life.val :=
    AdvancedEffectFacts.active_life he
  let seats := (TwoDeck.abstract r).seats
  have hs' : ∀ p, TwoDeck.seatValid (decks p) (seats p) := by
    intro p
    cases p
    · exact hs .One
    · exact hs .Two
  have hab : TwoDeck.abstract (finish r) = CombatState.finish (TwoDeck.abstract g) seats := by
    have hout := AdvancedEffectFacts.outcome he
    obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := he
    have hz : (dl = 0#u16) ↔ dl.val = 0 := by scalar_tac
    have hdLife : (seats (TwoDeck.other (TwoDeck.player g.active))).life = dl.val := by
      cases hg : g.active <;>
        simp [seats,hr,TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer,TwoDeck.player,
          TwoDeck.other,Array.set_val_eq,hurtSeats,credited,idx,Foundation.other,hg,
          ho0.life,ho1.life,hm0.life,hm1.life]
    simp only [CombatState.finish,show (TwoDeck.abstract g).active = TwoDeck.player g.active from rfl,hdLife]
    simp [finish,seats,hr,TwoDeck.abstract,TwoDeck.phase,TwoDeck.loss,ho,hz,ha]
  have hid : (TwoDeck.boardIds (CombatState.finish (TwoDeck.abstract g) seats)).Sublist
      (TwoDeck.boardIds (TwoDeck.abstract g)) := by
    simpa [TwoDeck.boardIds,CombatState.finish,seats,TwoDeck.abstract,TwoDeck.seat,
      TwoDeck.permanent,List.map_map,Function.comp_def,seatAt,TwoDeck.player] using hi0.append hi1
  refine ⟨?_,?_,?_⟩
  · rw [hab]
    apply CombatState.finish_valid h.valid (Or.inr (by simp [TwoDeck.abstract,TwoDeck.phase,hp]))
      (by simp [TwoDeck.abstract,ho]) seats hs' hid
    exact hactive
  · have hb := AdvancedPreservation.effect_capacity he
    have h0 := hb .One
    have h1 := hb .Two
    have hbudget := h.budget
    simp only [DeploymentState.Budget,DeploymentState.used,TwoDeck.abstract,TwoDeck.seat,
      List.length_map,TwoDeck.atPlayer] at hbudget ⊢
    simp only [finish,seatAt,TwoDeck.atPlayer,TwoDeck.player,alloc.vec.Vec.length] at h0 h1 ⊢
    have hnext : r.next_id = g.next_id := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := he
      rfl
    rw [hnext]
    omega
  · apply (abstract_clock (finish r)).mpr
    exact ⟨hl,by simp [finish]⟩

end AdvancedPostGame
