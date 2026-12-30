import InteractionInventory

open Aeneas Aeneas.Std mtg_engine

namespace InteractionInventoryResolution
open InteractionInventory InteractionCreatureTargets InteractionCreatureDamage
open OpeningActions OpeningTransition

theorem damage_cards (before after : Seat) (id : U8) (amount : U16)
    (he : SeatEffect before after id amount) :
    after.board.val.map Permanent.card = before.board.val.map Permanent.card := by
  have mapped := congrArg (List.map TwoDeck.Permanent.card) he.2.2.2.2
  simp only [List.map_map, Function.comp_def, TwoDeck.permanent, marked] at mapped
  apply List.ext_getElem
  · have length := congrArg List.length mapped
    simpa using length
  · intro i hi hj
    have hi' : i < after.board.val.length := by simpa using hi
    have hj' : i < before.board.val.length := by simpa using hj
    have value := congrArg (fun xs => xs[i]?) mapped
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.map_some, Option.some.injEq] at value
    simp only [List.getElem_map]
    scalar_tac

theorem seat_damage_conserves (before after : Seat) (id : U8) (amount : U16)
    (he : SeatEffect before after id amount) : seatCards after = seatCards before := by
  simp only [seatCards, he.2.1, he.2.2.1, he.2.2.2.1, damage_cards before after id amount he]

theorem target_conserves (g r : Game) (target : Target) (amount : U16)
    (he : Effect g target amount r) (p : Player) : inventory r p = inventory g p := by
  cases target with
  | Player player =>
    obtain ⟨life, hl, hr⟩ := he
    subst r
    cases player <;> cases p <;> simp [inventory, seatCards, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq]
  | Creature id =>
    simp only [Effect] at he
    split at he
    · obtain ⟨s0, s1, hr, h0, h1⟩ := he
      subst r
      have c0 := seat_damage_conserves g.seats[0] s0 id amount h0
      have c1 := seat_damage_conserves g.seats[1] s1 id amount h1
      cases p <;> simp [inventory, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, c0, c1]
    · subst r; rfl

theorem effects_conserve (g r : Game) (targets : Targets) (first second : U16)
    (he : InteractionEffects.Effects g targets first second r) (p : Player) :
    inventory r p = inventory g p := by
  cases targets with
  | None => subst r; rfl
  | One a => exact target_conserves g r a first he p
  | Two a b =>
    obtain ⟨middle, h1, h2⟩ := he
    exact (target_conserves middle r b second h2 p).trans (target_conserves g middle a first h1 p)

/-- Actual lethal removal transfers cards to graveyard, retaining the complete
    seat inventory even when several creatures die simultaneously. -/
@[step] theorem removal_conserves (s : Seat) (dt : Array Bool 240#usize)
    (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52)
    (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (physical : ∀ p ∈ s.board.val, p.token = none)
    (ht : ∀ p ∈ s.board.val, PermanentToughness.Bounds p) :
    Seat.remove_lethal s dt ⦃ r => (seatCards r).Perm (seatCards s) ⦄ := by
  step with AdvancedDeaths.remove_checked s dt hb hg hc hi ht as ⟨r, hl, hh, hlib, hgrave, hboard⟩
  simp only [seatCards, hh, hlib, hgrave, hboard]
  have original : s.board.val.filter (fun p => p.token.isNone) = s.board.val := by
    apply List.filter_eq_self.mpr
    intro p hp; simp [physical p hp]
  have retained : (AdvancedDeaths.survivors dt s.board.val).filter (fun p => p.token.isNone) =
      AdvancedDeaths.survivors dt s.board.val := by
    apply List.filter_eq_self.mpr
    intro p hp; simp [physical p ((AdvancedDeaths.survivors_sublist dt s.board.val).subset hp)]
  have part := AdvancedDeaths.partition dt s.board.val
  rw [original,retained] at part
  have partition := List.perm_append_comm.trans part
  simpa only [List.append_assoc] using partition.append_left (s.hand.val ++ s.library.val ++ s.graveyard.val)

theorem insert_before_tail (front tail : List cards.Card) (card : cards.Card) :
    (front ++ [card] ++ tail).Perm (front ++ tail ++ [card]) := by
  simpa only [List.append_assoc] using (List.perm_append_comm : ([card] ++ tail).Perm (tail ++ [card])).append_left front

/-- Resolving a creature removes its card from the stack inventory and adds
    that same card to its controller's battlefield. -/
theorem creature_move (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (hstack : g.stack.val = rest.val ++ [spell])
    (board : alloc.vec.Vec Permanent) (next : U8)
    (hboard : board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val ++
      [⟨g.next_id, spell.card, none, false, true, 0#u16, 0#u16, spells.Temporary.NONE⟩]) (p : Player) :
    (inventory {InteractionStack.popped g rest with seats := g.seats.set (actorIndex spell.controller) {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board := board}, next_id := next} p).Perm (inventory g p) := by
  have moved := insert_before_tail (seatCards (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)))
    (stackCards rest.val spell.controller) spell.card
  cases hc : spell.controller <;> cases p
  all_goals
    simp [inventory, seatCards, stackCards, InteractionStack.popped, hstack, hboard, hc,
      actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.append_assoc] at moved ⊢
  all_goals exact moved

@[step] theorem creature_resolution_preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (hstack : g.stack.val = rest.val ++ [spell])
    (hv : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second)
    (hprogram : ∀ program, (Mana.facts spell.card).ability ≠ .Spell program)
    (hi : g.next_id.val < 255) (room : g.triggers.pending.length < Usize.max) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Conserved decks r ⦄ := by
  have mem : spell ∈ g.stack.val := by rw [hstack]; simp
  have hc := stack_supported decks g h spell mem
  have total := seat_total decks g h spell.controller
  have big : 40 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  have hb : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max := by omega
  have checked := InteractionResolution.creature_resolves_expanded (InteractionStack.popped g rest) spell ordinary hc hv hprogram hb hi room
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨board, next, batch, hn, hboard, pending, active, he⟩ := hr
  rw [he]
  intro p
  simpa only [inventory,InteractionStack.popped] using (creature_move g rest spell hstack board next hboard p).trans (h p)

/-- Damage spells transfer the popped card to graveyard before state-based
    removal; the temporary absence from the stack is exactly accounted for. -/
theorem grave_move (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (hstack : g.stack.val = rest.val ++ [spell])
    (grave : alloc.vec.Vec cards.Card)
    (hgrave : grave.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card])
    (p : Player) :
    (inventory {InteractionStack.popped g rest with seats := g.seats.set (actorIndex spell.controller) {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with graveyard := grave}} p).Perm (inventory g p) := by
  let s := TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)
  have moved := insert_before_tail (s.hand.val ++ s.library.val ++ s.graveyard.val)
    (s.board.val.map Permanent.card ++ stackCards rest.val spell.controller) spell.card
  cases hc : spell.controller <;> cases p
  all_goals
    simp [inventory, seatCards, stackCards, InteractionStack.popped, hstack, hgrave, hc, s,
      actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.append_assoc] at moved ⊢
  all_goals exact moved

theorem seats_conserve (g r : Game) (hstack : r.stack = g.stack)
    (hseats : ∀ p, (seatCards (TwoDeck.atPlayer r.seats (TwoDeck.player p))).Perm
      (seatCards (TwoDeck.atPlayer g.seats (TwoDeck.player p)))) (p : Player) :
    (inventory r p).Perm (inventory g p) := by
  unfold inventory
  rw [hstack]
  exact (hseats p).append_right _

@[step] theorem pruning_conserves (g : Game) (hcs : g.combat.length ≤ 40)
    (hb : ∀ p, (AdvancedSurvivors.board g p).length ≤ 40)
    (hu : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      ∀ q ∈ (AdvancedSurvivors.board g player).val, p.id = q.id → p = q)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.surviving_combat g ⦃ r => ∀ p, inventory r p = inventory g p ⦄ := by
  have checked := AdvancedSurvivors.retain g hcs hb hu hblocks
  apply WP.spec_mono checked
  intro r hr p
  rw [hr.1]
  rfl

theorem finishing_conserves (g : Game) (p : Player) :
    inventory (InteractionDamageResolution.finish g) p = inventory g p := by
  unfold InteractionDamageResolution.finish
  split_ifs <;> rfl

end InteractionInventoryResolution
