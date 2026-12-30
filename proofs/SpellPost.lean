import SpellStateBased
import SpellConservation
import SpellProgram

open Aeneas Aeneas.Std mtg_engine
namespace SpellPost
open OpeningTransition OpeningActions InteractionEffects

structure SeatDomain (s : Seat) : Prop where
  board : s.board.length ≤ 40
  grave : s.graveyard.length ≤ 40
  cards : ∀ p ∈ s.board.val, p.card.val < 52
  ids : ∀ p ∈ s.board.val, p.id.val < 80
  toughness : ∀ p ∈ s.board.val,
    PermanentToughness.Bounds p
  unique : ∀ p ∈ s.board.val, ∀ q ∈ s.board.val, p.id = q.id → p = q

structure Ready (g : Game) (spell : StackSpell) : Prop where
  seats : ∀ i : Fin 2, SeatDomain g.seats.val[i.val]
  room : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.length < 40
  combat : g.combat.length ≤ 40
  blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40

def seated (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) :=
  g.seats.set (actorIndex spell.controller)
    {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with graveyard := grave}

def cleared (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) (s0 s1 : Seat) : Game :=
  {g with seats := ((seated g spell grave).set 0#usize s0).set 1#usize s1}

def Removed (before after : Seat) : Prop :=
  after.life = before.life ∧ after.hand = before.hand ∧ after.library = before.library ∧
  after.graveyard.val = before.graveyard.val ++ SpellStateBased.deaths (Array.repeat 240#usize false) before.board.val ∧
  after.board.val = SpellStateBased.survivors (Array.repeat 240#usize false) before.board.val

def Post (g : Game) (spell : StackSpell) (pruned : Game) : Prop :=
  ∃ (grave : alloc.vec.Vec cards.Card) (s0 s1 : Seat),
    grave.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] ∧
    Removed (seated g spell grave).val[0] s0 ∧ Removed (seated g spell grave).val[1] s1 ∧
    pruned = {cleared g spell grave s0 s1 with combat := pruned.combat} ∧
    pruned.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries (cleared g spell grave s0 s1) g.combat.val

theorem pushed_domain (s : Seat) (h : SeatDomain s) (card : cards.Card)
    (hg : s.graveyard.length < 40) (grave : alloc.vec.Vec cards.Card)
    (he : grave.val = s.graveyard.val ++ [card]) : SeatDomain {s with graveyard := grave} := by
  refine ⟨h.board,?_,h.cards,h.ids,h.toughness,h.unique⟩
  change grave.val.length ≤ 40
  rw [he,List.length_append,List.length_singleton]
  change s.graveyard.val.length < 40 at hg
  omega

theorem domains (g : Game) (spell : StackSpell) (h : Ready g spell) (grave : alloc.vec.Vec cards.Card)
    (he : grave.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card]) :
    SeatDomain (seated g spell grave).val[0] ∧ SeatDomain (seated g spell grave).val[1] := by
  cases hp : spell.controller
  · have hs := pushed_domain g.seats.val[0] (h.seats 0) spell.card
      (by simpa [TwoDeck.atPlayer,TwoDeck.player,hp] using h.room) grave
      (by simpa [TwoDeck.atPlayer,TwoDeck.player,hp] using he)
    simpa [seated,actorIndex,TwoDeck.atPlayer,TwoDeck.player,hp,Array.set_val_eq] using And.intro hs (h.seats 1)
  · have hs := pushed_domain g.seats.val[1] (h.seats 1) spell.card
      (by simpa [TwoDeck.atPlayer,TwoDeck.player,hp] using h.room) grave
      (by simpa [TwoDeck.atPlayer,TwoDeck.player,hp] using he)
    simpa [seated,actorIndex,TwoDeck.atPlayer,TwoDeck.player,hp,Array.set_val_eq] using And.intro (h.seats 0) hs

theorem removed_domain (s after : Seat) (h : SeatDomain s) (hr : Removed s after) :
    after.board.length ≤ 40 ∧
      (∀ p ∈ after.board.val, ∀ q ∈ after.board.val, p.id = q.id → p = q) := by
  constructor
  · change after.board.val.length ≤ 40
    rw [hr.2.2.2.2]
    exact le_trans (SpellStateBased.survivors_length _ _) h.board
  · intro p hp q hq he
    rw [hr.2.2.2.2] at hp hq
    exact h.unique p ((SpellStateBased.survivor_origin _ _ p).mp hp).1 q
      ((SpellStateBased.survivor_origin _ _ q).mp hq).1 he

/-- The append, both actual lethal scans and combat pruning all succeed from
    structural bounds; no successful-helper outputs are premises. -/
theorem cleanup (g : Game) (spell : StackSpell) (h : Ready g spell) :
    ∃ (grave : alloc.vec.Vec cards.Card) (s0 s1 : Seat) (pruned : Game),
      grave.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] ∧
      Seat.remove_lethal (seated g spell grave).val[0] (Array.repeat 240#usize false) = .ok s0 ∧
      Seat.remove_lethal ((seated g spell grave).set 0#usize s0).val[1] (Array.repeat 240#usize false) = .ok s1 ∧
      Game.surviving_combat (cleared g spell grave s0 s1) = .ok pruned ∧ Post g spell pruned := by
  have big : 40 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
  have cap := lt_of_lt_of_le h.room big
  obtain ⟨grave,hpush,hgrave⟩ := exact_result _ _
    (alloc.vec.Vec.push_spec (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard spell.card cap)
  obtain ⟨d0,d1⟩ := domains g spell h grave hgrave
  obtain ⟨s0,hs0,hl0,hh0,hlib0,hg0,hb0⟩ := exact_result _ _
    (SpellStateBased.remove_checked (seated g spell grave).val[0] (Array.repeat 240#usize false)
      d0.board d0.grave d0.cards d0.ids d0.toughness)
  obtain ⟨s1,hs1,hl1,hh1,hlib1,hg1,hb1⟩ := exact_result _ _
    (SpellStateBased.remove_checked (seated g spell grave).val[1] (Array.repeat 240#usize false)
      d1.board d1.grave d1.cards d1.ids d1.toughness)
  have rem0 : Removed (seated g spell grave).val[0] s0 := ⟨hl0,hh0,hlib0,hg0,hb0⟩
  have rem1 : Removed (seated g spell grave).val[1] s1 := ⟨hl1,hh1,hlib1,hg1,hb1⟩
  have dr0 := removed_domain _ _ d0 rem0
  have dr1 := removed_domain _ _ d1 rem1
  let result := cleared g spell grave s0 s1
  have boards : ∀ p, (AdvancedSurvivors.board result p).length ≤ 40 := by
    intro p
    cases p
    · simpa [result,cleared,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using dr0.1
    · simpa [result,cleared,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using dr1.1
  have unique : ∀ player, ∀ p ∈ (AdvancedSurvivors.board result player).val,
      ∀ q ∈ (AdvancedSurvivors.board result player).val, p.id = q.id → p = q := by
    intro player
    cases player
    · simpa [result,cleared,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using dr0.2
    · simpa [result,cleared,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using dr1.2
  obtain ⟨pruned,hprune,hframe,hcombat⟩ := exact_result _ _
    (AdvancedSurvivors.retain result h.combat boards unique h.blockers)
  refine ⟨grave,s0,s1,pruned,hgrave,hs0,?_,hprune,grave,s0,s1,hgrave,rem0,rem1,hframe,hcombat⟩
  simpa [Array.set_val_eq] using hs1

/-- Resource and structural conditions at the boundary of one program.
    The next/post fields are preservation obligations over semantic effects. -/
structure Composition (g : Game) (spell : StackSpell) (program : spells.Program) : Prop where
  targets : SpellTargets.Ready g
  head : SpellInstruction.Ready g spell program.first
  next : ∀ middle failedHead,
    SpellInstruction.Effect g spell program.first
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failedHead middle →
    ∀ instruction, program.second = some instruction → SpellInstruction.Ready middle spell instruction
  post : ∀ after failed,
    SpellProgram.Executed g after spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed → Ready after spell

/-- The complete extracted resolver from semantic composition conditions.
    Initial whole-game invariants must still establish these resource domains. -/
@[step] theorem resolve (g : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none)
    (targets : SpellTargets.Ready g)
    (head : SpellInstruction.Ready g spell program.first)
    (next : ∀ middle failedHead,
      SpellInstruction.Effect g spell program.first
        (SpellTargets.slotLegal g program spell.targets .First)
        (SpellTargets.slotLegal g program spell.targets .Second) failedHead middle →
      ∀ instruction, program.second = some instruction → SpellInstruction.Ready middle spell instruction)
    (post : ∀ after failed,
      SpellProgram.Executed g after spell program
        (SpellTargets.slotLegal g program spell.targets .First)
        (SpellTargets.slotLegal g program spell.targets .Second) failed → Ready after spell) :
    spells.Game.resolve_program g spell program ⦃ r =>
      ∃ after failed pruned,
        SpellProgram.Executed g after spell program
          (SpellTargets.slotLegal g program spell.targets .First)
          (SpellTargets.slotLegal g program spell.targets .Second) failed ∧
        Post after spell pruned ∧ r = SpellProgram.finish pruned spell.controller failed ⦄ := by
  obtain ⟨result,he,hex⟩ := exact_result _ _ (SpellProgram.effects_refines g spell program
    (SpellTargets.slotLegal g program spell.targets .First)
    (SpellTargets.slotLegal g program spell.targets .Second) head next)
  obtain ⟨after,failed⟩ := result
  have domain := post after failed hex
  obtain ⟨grave,s0,s1,pruned,hgrave,h0,h1,hprune,hpost⟩ := cleanup after spell domain
  have big : 40 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
  obtain ⟨d0,d1⟩ := domains after spell domain grave hgrave
  have ds : ∀ i : Fin 2, SeatDomain (seated after spell grave).val[i.val] := by
    intro i
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with hi | hi
    · simpa only [hi] using d0
    · simpa only [hi] using d1
  have removal := TriggerLegacyDeaths.removal_eq
    {after with seats := seated after spell grave} (Array.repeat 240#usize false)
    (fun i => (ds i).board) (fun i => (ds i).cards)
    (fun i => (ds i).ids) (fun i p hp =>
      PermanentToughness.succeeds p (by have := (ds i).cards p hp; omega) ((ds i).toughness p hp))
  rw [h0] at removal
  simp only [bind_ok] at removal
  rw [h1] at removal
  simp only [bind_ok] at removal
  step with SpellProgram.resolves g after spell program ordinary targets failed he
    (lt_of_lt_of_le domain.room big) grave hgrave s0 s1 pruned
    ⟨removal,hprune⟩
    as ⟨r,hr⟩
  exact ⟨after,failed,pruned,hex,hpost,hr⟩

#print axioms resolve
#print axioms cleanup
end SpellPost
