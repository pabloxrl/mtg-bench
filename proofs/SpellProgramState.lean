import SpellPostFacts
import TurnPreserve

open Aeneas Aeneas.Std mtg_engine
namespace SpellProgramState

structure Data (g r : Game) (controller : Player) (failed : Bool) : Prop where
  frame : r = {g with seats := r.seats,combat := r.combat}
  life : ∀ i : Fin 2, r.seats.val[i.val].life = g.seats.val[i.val].life
  library : ∀ i : Fin 2, r.seats.val[i.val].library.length ≤ g.seats.val[i.val].library.length
  empty : failed = true → (TwoDeck.atPlayer r.seats (TwoDeck.player controller)).library.val = []
  origins : ∀ i : Fin 2, ∀ q ∈ r.seats.val[i.val].board.val,
    ∃ p ∈ g.seats.val[i.val].board.val, SpellProgramFacts.Origin p q
  stable : ∀ i : Fin 2, ∀ p ∈ r.seats.val[i.val].board.val,
    SpellStateBased.dead (Array.repeat 240#usize false) p = false
  combat : r.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries r g.combat.val

theorem data (g after r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (hc : spell.card.val < 52)
    (ability : (Mana.facts spell.card).ability = .Spell program)
    (effect : SpellProgram.Executed g after spell program first second failed)
    (post : SpellPost.Post after spell r) : Data g r spell.controller failed := by
  have e := SpellProgramFacts.executed g after spell program first second failed hc ability effect
  have p := SpellPostFacts.post after r spell post
  refine ⟨?_,?_,?_,?_,?_,SpellPostFacts.stable after r spell post,?_⟩
  · have identity := SpellNoAllocation.executed g after spell program first second failed
      (SpellNoAllocation.ordinary spell.card hc program ability) effect
    rw [p.frame,e.frame]
    simp only [identity]
  · intro i; exact (p.life i).trans (e.life i)
  · intro i; rw [p.library i]; exact e.library i
  · intro failed'
    rw [SpellPostFacts.library_player after r spell post spell.controller]
    exact e.empty failed'
  · intro i q hq
    exact e.origins i q ((p.board i).subset hq)
  · have combat : after.combat = g.combat := by rw [e.frame]
    simpa only [combat] using p.combat

theorem Data.origin_player {g r controller failed} (h : Data g r controller failed)
    (player : Player) (q : Permanent)
    (hq : q ∈ (TwoDeck.atPlayer r.seats (TwoDeck.player player)).board.val) :
    ∃ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val, SpellProgramFacts.Origin p q := by
  cases player
  · exact h.origins 0 q hq
  · exact h.origins 1 q hq

theorem Data.life_player {g r controller failed} (h : Data g r controller failed) (player : Player) :
    (TwoDeck.atPlayer r.seats (TwoDeck.player player)).life =
      (TwoDeck.atPlayer g.seats (TwoDeck.player player)).life := by
  cases player
  · exact h.life 0
  · exact h.life 1

theorem inventory {decks : TwoDeck.Player → cards.Deck} {g}
    (h : InteractionInventory.Conserved (fun p => decks (TwoDeck.player p)) g) :
    ∀ p : TwoDeck.Player,
      (TwoDeck.allCards ((TwoDeck.abstract g).seats p) ++
        (((TwoDeck.abstract g).stack.filter (fun spell => spell.2 == p)).map Prod.fst)).Perm (TwoDeck.deck (decks p)) := by
  intro p
  cases p
  · have mapped := (h .One).map (fun c => c.val)
    simpa only [SpellInventoryBridge.inventory_map,SpellInventoryBridge.deck_map,TwoDeck.player] using mapped
  · have mapped := (h .Two).map (fun c => c.val)
    simpa only [SpellInventoryBridge.inventory_map,SpellInventoryBridge.deck_map,TwoDeck.player] using mapped

/-- Stable program survivors retain old damage marks and have effective, not
    printed, toughness. Inventory establishes every zone bound. -/
theorem seats {decks g r controller failed rest} (h : DeploymentInvariant.Inv decks g)
    (data : Data (InteractionStack.popped g rest) r controller failed)
    (conserved : InteractionInventory.Conserved (fun p => decks (TwoDeck.player p)) r) :
    ∀ p : TwoDeck.Player, TwoDeck.seatValid (decks p) ((TwoDeck.abstract r).seats p)
      (((TwoDeck.abstract r).stack.filter (fun spell => spell.2 == p)).map Prod.fst) := by
  have inv := inventory conserved
  have boards : ∀ player, ∀ q ∈ (TwoDeck.atPlayer r.seats (TwoDeck.player player)).board.val,
      q.card.val < 52 ∧ q.damage.val ≤ 240 ∧
        (TwoDeck.land q.card.val ∨ (q.damage.val : Int) < TwoDeck.effectiveToughness (TwoDeck.permanent q)) := by
    intro player q hq
    obtain ⟨p,hp,attrs,damage⟩ := data.origin_player player q hq
    have old := (h.valid.1 (TwoDeck.player player)).2.2.2.2.2.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have hc : q.card.val < 52 := by rw [← attrs.2.1]; exact old.1
    have stable : SpellStateBased.dead (Array.repeat 240#usize false) q = false := by
      cases player
      · exact data.stable 0 q hq
      · exact data.stable 1 q hq
    refine ⟨hc,by rw [← damage]; exact old.2.1,?_⟩
    have land : SpellTargets.land (Mana.facts q.card).card_type = true ↔ TwoDeck.land q.card.val := by
      have eq := (SpellTargets.land_refines q.card hc).symm.trans
        (InteractionLandMenu.land_catalog_refines q.card hc)
      have same := Result.ok_injective eq
      rw [same]
      exact InteractionLandMenu.land_iff q.card hc
    have tough := PermanentToughness.abstract q (by omega : q.card.val < 60)
    simp only [SpellStateBased.dead,AdvancedDeaths.dead,tough,Bool.and_eq_false_iff,Bool.not_eq_false',
      Bool.or_eq_false_iff,decide_eq_false_iff_not,not_le] at stable
    rcases stable with hl | ht
    · left
      simp only [Bool.and_eq_true] at hl
      simpa [TwoDeck.land,or_assoc] using hl.2
    · right
      have less := ht.1
      omega
  intro p
  have count := (inv p).length_eq
  simp only [TwoDeck.allCards,List.length_append,List.length_map,DeploymentState.deck_length] at count
  refine ⟨inv p,?_,by omega,by omega,by omega,by omega,?_⟩
  · have before := (h.valid.1 p).2.1
    cases p
    · rw [show ((TwoDeck.abstract r).seats .one).life = ((TwoDeck.abstract g).seats .one).life from
        congrArg UScalar.val (data.life_player .One)]
      exact before
    · rw [show ((TwoDeck.abstract r).seats .two).life = ((TwoDeck.abstract g).seats .two).life from
        congrArg UScalar.val (data.life_player .Two)]
      exact before
  · intro q hq
    obtain ⟨raw,member,rfl⟩ := List.mem_map.mp hq
    cases p
    · exact boards .One raw member
    · exact boards .Two raw member

end SpellProgramState
