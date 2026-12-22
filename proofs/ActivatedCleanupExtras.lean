import ActivatedUpkeepClosure

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCleanupExtras
open ActivatedWindowExtras InteractionCleanup

theorem cleared (s r : Seat) (h : Cleared s r) :
    ∀ p ∈ r.board.val, p.damage.val ≤ 24 := by
  intro p hp
  rw [h.board] at hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  simp [TurnSeats.cleared]

theorem readied (s r : Seat) (h : Readied s r)
    (bounds : ∀ p ∈ s.board.val, p.damage.val ≤ 24) :
    ∀ p ∈ r.board.val, p.damage.val ≤ 24 := by
  intro p hp
  rw [h.board] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact bounds q hq

theorem tight (g r : Game) (bounded : ActivatedTightDamage.Tight g) (effect : Effect g r) :
    ActivatedTightDamage.Tight r := by
  unfold Effect at effect
  split at effect
  · subst r; exact bounded
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    have zero := cleared _ _ h0
    have one := cleared _ _ h1
    have new := readied _ _ hr (by split <;> assumption)
    intro i
    fin_cases i <;> cases active : g.active <;>
      simp [Foundation.other,OpeningTransition.actorIndex,Array.set_val_eq,active]
    all_goals first | exact zero | exact one | exact new

theorem life (g r : Game) (effect : Effect g r) :
    ∀ p, (AdvancedResolve.seatAt r p).life = (AdvancedResolve.seatAt g p).life := by
  unfold Effect at effect
  split at effect
  · subst r; exact fun _ => rfl
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    have zero := h0.life
    have one := h1.life
    have new := hr.life
    intro p
    cases active : g.active <;> cases p <;>
      simp [AdvancedResolve.seatAt,Foundation.other,OpeningTransition.actorIndex,TwoDeck.player,
        TwoDeck.atPlayer,Array.set_val_eq,active] at zero one new ⊢
    all_goals first | exact zero | exact one | exact new.trans zero | exact new.trans one

theorem preserves (g r : Game) (extras : Extras g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (positive : 1 ≤ g.turn.val) (empty : g.combat.val = []) (effect : Effect g r) : Extras r := by
  have combat : r.combat.val = [] := by rw [(ActivatedCleanup.frames g r effect).2.2,empty]
  refine ⟨ActivatedCombatMembership.empty r combat,?_,tight g r extras.tight effect,ActivatedAllocations.empty r combat⟩
  intro _ player
  rw [life g r effect player]
  apply le_trans (extras.life live player)
  unfold Effect at effect
  split at effect
  · subst r; exact le_refl _
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    simp only [AdvancedClock.windowCeiling,point]
    exact AdvancedClock.cleanup_ceiling g _ phase rfl ht positive

#print axioms tight
#print axioms life
#print axioms preserves
end ActivatedCleanupExtras
