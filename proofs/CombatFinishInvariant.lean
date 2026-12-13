import CombatResolutionInvariant
import CombatReadyState
import CombatFinish

open Aeneas Aeneas.Std mtg_engine

namespace CombatInvariant
open CombatSnapshot CombatResolutionInvariant CombatLandDamage

theorem pending_witness {g i} (h : CombatPending.Domain g) (hn : CombatPending.Next g (some i)) :
    ∃ c ∈ (TwoDeck.abstract g).combat, c.blockers ≠ [] ∧
      ∃ a ∈ ((TwoDeck.abstract g).seats (TwoDeck.abstract g).active).board,
        a.id = c.attacker ∧ c.assigned.sum < TwoDeck.power a.card := by
  obtain ⟨hi,c,hc,hpending,_⟩ := hn
  have hcm : c ∈ g.combat.val := List.mem_of_getElem? hc
  obtain ⟨p,hp,hid,hcard,_⟩ := h.attackers c hcm
  refine ⟨TwoDeck.combat c,List.mem_map.mpr ⟨c,hcm,rfl⟩,?_,
    TwoDeck.permanent p,List.mem_map.mpr ⟨p,hp,rfl⟩,?_,?_⟩
  · simpa [TwoDeck.combat] using hpending.1
  · exact congrArg UScalar.val hid
  · have he := hpending.2
    rw [← hid, CombatPending.power_lookup_domain h p hp] at he
    exact he

theorem ready_game_valid {decks g i} (h : Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none)
    (hn : CombatPending.Next (prepare g g.combat) (some i)) :
    Inv decks (prepare g g.combat) := by
  have hd := (domain h).phase_actor .Damage g.active
  have hw := pending_witness hd.toDomain hn
  have he : TwoDeck.abstract (prepare g g.combat) = CombatState.ready (TwoDeck.abstract g) := rfl
  refine ⟨?_,h.budget⟩
  rw [he]
  apply CombatState.ready_valid h.valid (Or.inl (by simp [TwoDeck.abstract,TwoDeck.phase,hp]))
    (by simpa [TwoDeck.abstract] using ho)
  exact hw

@[step] theorem finish_blocks_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (CombatFinish.finish_blocks h hp ho)
  rintro ⟨ok,r⟩ ⟨hok,he⟩
  refine ⟨hok,?_⟩
  rcases he with ⟨hn,he⟩ | ⟨i,hn,rfl⟩
  · apply effect_valid h (Or.inl hp) ho g.combat ((domain h).phase_actor .Damage g.active) ?_ r he
    intro player p hp hl
    exact land_excluded h player p hp hl
  · exact ready_game_valid h hp ho hn

end CombatInvariant
