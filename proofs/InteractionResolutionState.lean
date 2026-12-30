import InteractionDamageResolution
import AdvancedSurvivors

open Aeneas Aeneas.Std mtg_engine

namespace InteractionResolutionState
open OpeningTransition OpeningActions InteractionDamageResolution

structure SeatDomain (s : Seat) : Prop where
  board : s.board.length ≤ 40
  grave : s.graveyard.length ≤ 40
  cards : ∀ p ∈ s.board.val, p.card.val < 52
  ids : ∀ p ∈ s.board.val, p.id.val < 80
  toughness : ∀ p ∈ s.board.val,
    PermanentToughness.Bounds p
  unique : ∀ p ∈ s.board.val, ∀ q ∈ s.board.val, p.id = q.id → p = q

/-- Removal establishes the battlefield conditions needed by combat pruning. -/
theorem removed_domain (s r : Seat) (h : SeatDomain s)
    (hr : r.board.val = AdvancedDeaths.survivors (Array.repeat 240#usize false) s.board.val) :
    r.board.length ≤ 40 ∧
      (∀ p ∈ r.board.val, ∀ q ∈ r.board.val, p.id = q.id → p = q) := by
  constructor
  · change r.board.val.length ≤ 40
    rw [hr]
    exact le_trans (AdvancedDeaths.survivors_length _ _) h.board
  · intro p hp q hq he
    rw [hr] at hp hq
    exact h.unique p ((AdvancedDeaths.survivor_origin _ _ _).mp hp).1
      q ((AdvancedDeaths.survivor_origin _ _ _).mp hq).1 he

/-- Exact stable-seat and combat frame produced by the real state-based removals. -/
def Removed (s r : Seat) : Prop :=
  r.life = s.life ∧ r.hand = s.hand ∧ r.library = s.library ∧
  r.graveyard.val = s.graveyard.val ++ AdvancedDeaths.deaths (Array.repeat 240#usize false) s.board.val ∧
  r.board.val = AdvancedDeaths.survivors (Array.repeat 240#usize false) s.board.val

def seated (after : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) :=
  after.seats.set (actorIndex spell.controller)
    {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}

def cleared (after : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) (r0 r1 : Seat) : Game :=
  {after with seats := ((seated after spell grave).set 0#usize r0).set 1#usize r1}

def Post (after : Game) (spell : StackSpell) (pruned : Game) : Prop :=
  ∃ (grave : alloc.vec.Vec cards.Card) (r0 r1 : Seat),
    grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] ∧
    Removed (seated after spell grave).val[0] r0 ∧
    Removed (seated after spell grave).val[1] r1 ∧
    pruned = {cleared after spell grave r0 r1 with combat := pruned.combat} ∧
    pruned.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries (cleared after spell grave r0 r1) after.combat.val

/-- Structural conditions discharge both actual lethal-removal operations and
    actual combat pruning after damage. Effects and registry selection are
    still explicit inputs; this is not a reachability theorem. -/
theorem resolves_detailed (g after : Game) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 37)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (he : effects g spell.targets first second = .ok after)
    (hg : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < Usize.max)
    (domains : ∀ grave : alloc.vec.Vec cards.Card,
      grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] →
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      SeatDomain seated.val[0] ∧ SeatDomain seated.val[1])
    (hcs : after.combat.length ≤ 40)
    (hblocks : ∀ c ∈ after.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell g spell ⦃ r => ∃ pruned, r = finish pruned ∧
      pruned.active = after.active ∧ pruned.stack = after.stack ∧
      pruned.mana = after.mana ∧ pruned.priority = after.priority ∧
      (∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
        AdvancedDeaths.dead (Array.repeat 240#usize false) p = false) ∧ Post after spell pruned ⦄ := by
  unfold Game.resolve_spell
  simp only [ordinary]
  rw [player_index_exact, InteractionCasting.catalog_facts spell.card (by omega)]
  simp only [bind_ok, hab]
  rw [instructions g spell first second]
  change (do let after ← effects g spell.targets first second; _) ⦃ r => _ ⦄
  rw [he]
  simp only [bind_ok]
  have ha := actor_index_bound spell.controller
  step as ⟨seat, back, hs, hback⟩
  have hseat : seat = TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) := by
    cases hp : spell.controller <;> simpa [actorIndex, TwoDeck.atPlayer, TwoDeck.player, hp] using hs
  rw [hseat]
  step as ⟨grave, hgrave⟩
  simp only [hback]
  obtain ⟨d0, d1⟩ := domains grave hgrave
  let pre : Game := {after with seats := seated after spell grave}
  have both : ∀ i : Fin 2, SeatDomain pre.seats[i.val] := by
    intro i
    fin_cases i
    · exact d0
    · exact d1
  have removal := TriggerLegacyDeaths.removal_eq pre (Array.repeat 240#usize false)
    (fun i => (both i).board) (fun i => (both i).cards)
    (fun i => (both i).ids) (fun i p hp =>
      PermanentToughness.succeeds p (by have := (both i).cards p hp; omega) ((both i).toughness p hp))
  dsimp only [pre,seated] at removal
  rw [removal]
  simp only [bind_tc_eq, Std.bind_assoc]
  let s0 := pre.seats.val[0]
  have hs0 : s0 = (seated after spell grave).val[0] := rfl
  have ds0 : SeatDomain s0 := d0
  have checked0 := AdvancedDeaths.remove_checked s0 (Array.repeat 240#usize false)
    ds0.board ds0.grave ds0.cards ds0.ids ds0.toughness
  dsimp only [s0,pre,seated] at checked0
  step with checked0 as ⟨r0, hl0, hh0, hlib0, hg0, hb0⟩
  let s1 := (pre.seats.set 0#usize r0).val[1]
  have hs1 : s1 = (seated after spell grave).val[1] := by
    simp [s1,pre,Array.set_val_eq]
  have ds1 : SeatDomain s1 := by rw [hs1]; exact d1
  have checked1 := AdvancedDeaths.remove_checked s1 (Array.repeat 240#usize false)
    ds1.board ds1.grave ds1.cards ds1.ids ds1.toughness
  dsimp only [s1,pre,seated] at checked1
  step with checked1 as ⟨r1, hl1, hh1, hlib1, hg1, hb1⟩
  have dr0 := removed_domain s0 r0 ds0 hb0
  have dr1 := removed_domain s1 r1 ds1 hb1
  let cleared : Game := {after with seats :=
    ((after.seats.set (actorIndex spell.controller)
      {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}).set 0#usize r0).set 1#usize r1}
  have boards : ∀ p, (AdvancedSurvivors.board cleared p).length ≤ 40 := by
    intro p
    cases p
    · simpa [cleared, AdvancedSurvivors.board, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq] using dr0.1
    · simpa [cleared, AdvancedSurvivors.board, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq] using dr1.1
  have unique : ∀ player, ∀ p ∈ (AdvancedSurvivors.board cleared player).val,
      ∀ q ∈ (AdvancedSurvivors.board cleared player).val, p.id = q.id → p = q := by
    intro player
    cases player
    · simpa [cleared, AdvancedSurvivors.board, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq] using dr0.2
    · simpa [cleared, AdvancedSurvivors.board, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq] using dr1.2
  step with AdvancedSurvivors.retain cleared hcs boards unique hblocks
    as ⟨pruned, hpruned, hcombat⟩
  have preserved : pruned.active = after.active ∧ pruned.stack = after.stack ∧
      pruned.mana = after.mana ∧ pruned.priority = after.priority := by rw [hpruned]; exact ⟨rfl,rfl,rfl,rfl⟩
  have stable : ∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
      AdvancedDeaths.dead (Array.repeat 240#usize false) p = false := by
    rw [hpruned]
    intro p hp
    have hp' : p ∈ r0.board.val ∨ p ∈ r1.board.val := by simpa [cleared, Array.set_val_eq] using hp
    rcases hp' with hp' | hp'
    · rw [hb0] at hp'
      exact ((AdvancedDeaths.survivor_origin _ _ _).mp hp').2
    · rw [hb1] at hp'
      exact ((AdvancedDeaths.survivor_origin _ _ _).mp hp').2
  have post : Post after spell pruned := by
    refine ⟨grave,r0,r1,hgrave,?_,?_,hpruned,hcombat⟩
    · exact ⟨hl0,hh0,hlib0,hg0,hb0⟩
    · simpa [Removed,seated,hs1,Array.set_val_eq] using And.intro hl1 (And.intro hh1 (And.intro hlib1 (And.intro hg1 hb1)))
  step as ⟨s0, hs0⟩
  rw [hs0]
  by_cases h0z : pruned.seats.val[0].life = 0#u16
  · simp only [h0z, ↓reduceIte]
    step as ⟨s1, hs1⟩
    rw [hs1]
    by_cases h1z : pruned.seats.val[1].life = 0#u16 <;>
      simp only [h1z, ↓reduceIte, WP.spec_ok]
    all_goals exact ⟨pruned, by simp [finish, h0z, h1z], preserved.1, preserved.2.1, preserved.2.2.1, preserved.2.2.2, stable, post⟩
  · simp only [h0z, ↓reduceIte]
    step as ⟨s1, hs1⟩
    rw [hs1]
    by_cases h1z : pruned.seats.val[1].life = 0#u16 <;>
      simp only [h1z, ↓reduceIte, WP.spec_ok]
    all_goals exact ⟨pruned, by simp [finish, h0z, h1z], preserved.1, preserved.2.1, preserved.2.2.1, preserved.2.2.2, stable, post⟩

/-- Retained stable-board contract, projected from the detailed actual frame. -/
theorem resolves (g after : Game) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 37)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (he : effects g spell.targets first second = .ok after)
    (hg : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < Usize.max)
    (domains : ∀ grave : alloc.vec.Vec cards.Card,
      grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] →
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      SeatDomain seated.val[0] ∧ SeatDomain seated.val[1])
    (hcs : after.combat.length ≤ 40)
    (hblocks : ∀ c ∈ after.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell g spell ⦃ r => ∃ pruned, r = finish pruned ∧
      pruned.active = after.active ∧ pruned.stack = after.stack ∧
      pruned.mana = after.mana ∧ pruned.priority = after.priority ∧
      (∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
        AdvancedDeaths.dead (Array.repeat 240#usize false) p = false) ⦄ := by
  apply WP.spec_mono (resolves_detailed g after spell first second ordinary hc hab he hg domains hcs hblocks)
  rintro r ⟨pruned,result,active,stack,mana,priority,stable,post⟩
  exact ⟨pruned,result,active,stack,mana,priority,stable⟩

end InteractionResolutionState
