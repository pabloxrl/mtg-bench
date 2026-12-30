import CombatInvariant

open Aeneas Aeneas.Std mtg_engine

namespace CombatInvariant
open DeploymentAPI CombatAPI

theorem actor_defender {decks g} (h : Inv decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) : TwoDeck.player g.actor = TwoDeck.other (TwoDeck.player g.active) := by
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h14,_,_,_,_,_,_,_⟩
  have he := (h14 (by simp [TwoDeck.abstract, TwoDeck.phase, hp])
    (by simp [TwoDeck.abstract, TwoDeck.phase, hp])).2
  simpa [TwoDeck.abstract, TwoDeck.phase, hp, point] using he

theorem abstract_block (g : Game) (n : Usize) (c : Combat) (b : U8)
    (blockers : alloc.vec.Vec U8) (assigned : alloc.vec.Vec U16) (combat : alloc.vec.Vec Combat)
    (hb : blockers.val = c.blockers.val ++ [b]) (ha : assigned.val = c.assigned.val ++ [0#u16])
    (hc : combat.val = g.combat.val.set n.val {c with blockers, assigned, blocked := true}) :
    TwoDeck.abstract {g with combat} = CombatState.block (TwoDeck.abstract g) n.val (TwoDeck.combat c) b.val := by
  simp [TwoDeck.abstract, CombatState.block, hc, List.map_set, TwoDeck.combat,
    CombatState.addBlock, hb, ha]

theorem block_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none) (blocker attacker : U8)
    (hm : Action.Block blocker attacker ∈ blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have hm' : Action.Block blocker attacker ∈ CombatMenus.blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (seat g).board.val := by
    simpa [blockMenu] using hm
  obtain ⟨⟨b, hb, hid, hland, ht, hallowed⟩, hfresh, _⟩ := (CombatMenus.block_mem _ _ _ _ _).mp hm'
  have had := actor_defender h hp point
  apply WP.spec_mono (CombatAPI.block g (block_domain h hp point ho) blocker attacker hm)
  rintro ⟨result, g'⟩ ⟨hr, n, c, blockers, assigned, combat, hn, hnc, hcid, hbs, has, hcs, rfl⟩
  have hab := abstract_block g n c blocker blockers assigned combat hbs has hcs
  refine ⟨hr, ?_, ?_, ?_, ?_, h.triggers_empty,h.plain,h.legacy⟩
  · rw [hab, ← hid]
    apply CombatState.block_valid h.valid (by simp [TwoDeck.abstract, TwoDeck.phase, hp])
      (by simp [TwoDeck.abstract, ho]) n.val (TwoDeck.combat c)
      (by simp [TwoDeck.abstract, List.getElem?_map, hnc]) (TwoDeck.permanent b)
    · have hbm : TwoDeck.permanent b ∈ ((TwoDeck.abstract g).seats (TwoDeck.player g.actor)).board := by
        exact List.mem_map.mpr ⟨b, by simpa using hb, rfl⟩
      simpa only [TwoDeck.abstract, had] using hbm
    · exact fun land => hland ⟨(DeploymentInvariant.plain_at h g.actor b (by simpa using hb)).1,land⟩
    · exact ht
    · simp only [TwoDeck.abstract, List.flatMap_map, List.mem_flatMap]
      rintro ⟨d, hd, hdb⟩
      have hn := hfresh d hd
      simp only [TwoDeck.combat, List.mem_map] at hdb
      obtain ⟨x, hx, he⟩ := hdb
      have hxid : x = blocker := by
        change x.val = b.id.val at he
        rw [← hid]
        scalar_tac
      exact hn (hxid ▸ hx)
  · rw [hab]
    exact CombatState.block_budget _ _ _ _ h.budget
  · exact h.clock
  · exact SpellResourceAllocation.seats_eq _ _ h.resources rfl

end CombatInvariant
