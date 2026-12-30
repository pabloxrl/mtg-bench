import InteractionInventoryResolution
import DamageCatalog
import SpellResolutionInventory

open Aeneas Aeneas.Std mtg_engine

namespace InteractionDamageInventory
open OpeningTransition OpeningActions InteractionDamageResolution
open InteractionResolutionState InteractionInventory InteractionInventoryResolution

/-- Actual damage resolution adds exactly the resolved card to its controller's
    inventory; damage, simultaneous removal, pruning and life finishing preserve
    all other cards. Intermediate structural domains remain explicit here. -/
def objectKeys (g : Game) : List (Nat × Nat) :=
  g.seats[0].board.val.map (fun p => (p.id.val, p.card.val)) ++ g.seats[1].board.val.map (fun p => (p.id.val, p.card.val))

def ResolutionFrame (before after : Game) : Prop :=
  after.next_id = before.next_id ∧ after.stack = before.stack ∧
  (∀ p : Player, (TwoDeck.atPlayer after.seats (TwoDeck.player p)).hand =
      (TwoDeck.atPlayer before.seats (TwoDeck.player p)).hand ∧
    (TwoDeck.atPlayer after.seats (TwoDeck.player p)).library =
      (TwoDeck.atPlayer before.seats (TwoDeck.player p)).library) ∧
  (objectKeys after).Sublist (objectKeys before)

theorem resolves_full (g after : Game) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 52)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (he : effects g spell.targets first second = .ok after)
    (physical : SpellPhysical.Physical after)
    (hg : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < Usize.max)
    (domains : ∀ grave : alloc.vec.Vec cards.Card,
      grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] →
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      SeatDomain seated.val[0] ∧ SeatDomain seated.val[1])
    (hcs : after.combat.length ≤ 40)
    (hblocks : ∀ c ∈ after.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell g spell ⦃ r => (∀ p,
      (inventory r p).Perm (inventory after p ++ if spell.controller = p then [spell.card] else [])) ∧ ResolutionFrame after r ⦄ := by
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
    (fun i => (both i).ids) (fun i p hp => PermanentToughness.succeeds p (by have hc := (both i).cards p hp; omega) ((both i).toughness p hp))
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
  let added : Game := {after with seats := after.seats.set (actorIndex spell.controller) {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}}
  change r0.hand = s0.hand at hh0
  change r0.library = s0.library at hlib0
  change r0.graveyard.val = s0.graveyard.val ++ AdvancedDeaths.deaths (Array.repeat 240#usize false) s0.board.val at hg0
  change r0.board.val = AdvancedDeaths.survivors (Array.repeat 240#usize false) s0.board.val at hb0
  change r1.hand = s1.hand at hh1
  change r1.library = s1.library at hlib1
  change r1.graveyard.val = s1.graveyard.val ++ AdvancedDeaths.deaths (Array.repeat 240#usize false) s1.board.val at hg1
  change r1.board.val = AdvancedDeaths.survivors (Array.repeat 240#usize false) s1.board.val at hb1
  have seatedPhysical : ∀ i : Fin 2, ∀ p ∈ (seated after spell grave).val[i.val].board.val, p.token = none := by
    intro i
    have board : (seated after spell grave).val[i.val].board = after.seats.val[i.val].board := by
      fin_cases i <;> cases player : spell.controller <;>
        simp [seated,TwoDeck.atPlayer,TwoDeck.player,actorIndex,Array.set_val_eq,player]
    rw [board]
    exact physical i
  have perm0 : (seatCards r0).Perm (seatCards s0) :=
    SpellResolutionInventory.removed s0 r0 (by rw [hs0]; exact seatedPhysical 0)
      ⟨hl0,hh0,hlib0,hg0,hb0⟩
  have perm1 : (seatCards r1).Perm (seatCards s1) :=
    SpellResolutionInventory.removed s1 r1 (by rw [hs1]; exact seatedPhysical 1)
      ⟨hl1,hh1,hlib1,hg1,hb1⟩
  have cleared_perm : ∀ p, (inventory cleared p).Perm (inventory added p) := by
    apply seats_conserve added cleared rfl
    intro p
    cases p
    · simpa [cleared, added, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, hs0, seated] using perm0
    · simpa [cleared, added, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, hs1, seated] using perm1
  have added_perm : ∀ p, (inventory added p).Perm
      (inventory after p ++ if spell.controller = p then [spell.card] else []) := by
    intro p
    let seat := TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)
    have moved := insert_before_tail (seat.hand.val ++ seat.library.val ++ seat.graveyard.val)
      (seat.board.val.map Permanent.card ++ stackCards after.stack.val p) spell.card
    cases hc : spell.controller <;> cases p
    all_goals
      simp [inventory, seatCards, added, seat, hc, hgrave, actorIndex,
        TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.append_assoc] at moved ⊢
    all_goals exact moved
  have conserved : ∀ p, (inventory pruned p).Perm
      (inventory after p ++ if spell.controller = p then [spell.card] else []) := by
    intro p
    rw [hpruned]
    exact (cleared_perm p).trans (added_perm p)
  have frame : ResolutionFrame after pruned := by
    rw [hpruned]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro p
      cases p <;> cases hc : spell.controller <;>
        simp [cleared, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq,
          hh0, hh1, hlib0, hlib1, hs0, hs1, actorIndex, hc, s0, s1, pre, seated]
    · have sub0 := (List.filter_sublist (p := fun p => !(AdvancedDeaths.dead (Array.repeat 240#usize false) p)) (l := s0.board.val)).map (fun p => (p.id.val, p.card.val))
      have sub1 := (List.filter_sublist (p := fun p => !(AdvancedDeaths.dead (Array.repeat 240#usize false) p)) (l := s1.board.val)).map (fun p => (p.id.val, p.card.val))
      have joined := sub0.append sub1
      cases hc : spell.controller <;>
        simpa [objectKeys, cleared, Array.set_val_eq, hb0, hb1, AdvancedDeaths.survivors,
          hs0, hs1, actorIndex, TwoDeck.atPlayer, TwoDeck.player, hc, s0, s1, pre, seated] using joined
  step as ⟨s0, hs0⟩
  rw [hs0]
  by_cases h0z : pruned.seats.val[0].life = 0#u16
  · simp only [h0z, ↓reduceIte]
    step as ⟨s1, hs1⟩
    rw [hs1]
    by_cases h1z : pruned.seats.val[1].life = 0#u16 <;>
      simp only [h1z, ↓reduceIte, WP.spec_ok]
    all_goals exact ⟨conserved, frame⟩
  · simp only [h0z, ↓reduceIte]
    step as ⟨s1, hs1⟩
    rw [hs1]
    by_cases h1z : pruned.seats.val[1].life = 0#u16 <;>
      simp only [h1z, ↓reduceIte, WP.spec_ok]
    all_goals exact ⟨conserved, frame⟩

theorem resolves (g after : Game) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 52)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (he : effects g spell.targets first second = .ok after)
    (physical : SpellPhysical.Physical after)
    (hg : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < Usize.max)
    (domains : ∀ grave : alloc.vec.Vec cards.Card,
      grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] →
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      SeatDomain seated.val[0] ∧ SeatDomain seated.val[1])
    (hcs : after.combat.length ≤ 40)
    (hblocks : ∀ c ∈ after.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell g spell ⦃ r => ∀ p,
      (inventory r p).Perm (inventory after p ++ if spell.controller = p then [spell.card] else []) ⦄ := by
  apply WP.spec_mono (resolves_full g after spell first second ordinary hc hab he physical hg domains hcs hblocks)
  intro r hr
  exact hr.1

/-- Complete actual damage-resolution conservation after a checked LIFO pop.
    Card support and graveyard capacity follow from the conserved input decks. -/
theorem preserves_full (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (physical : SpellPhysical.Physical g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (ordinary : spell.ability = none)
    (hstack : g.stack.val = rest.val ++ [spell]) (first second : U16)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (hd : InteractionEffects.Ready g (first.val + second.val))
    (hcs : g.combat.length ≤ 40)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Conserved decks r ∧ ResolutionFrame (InteractionStack.popped g rest) r ⦄ := by
  let input := InteractionStack.popped g rest
  have mem : spell ∈ g.stack.val := by rw [hstack]; simp
  have hc := DamageCatalog.legacy spell.card (stack_supported decks g h spell mem) first second hab
  have original_room := controller_grave_room decks g h spell mem
  obtain ⟨after, he, effect, ready⟩ := InteractionEffects.exact_result _ _
    (InteractionEffects.effects input spell.targets first second hd)
  have frame := InteractionEffects.effects_frame input after spell.targets first second effect
  have player_graves : ∀ player, (TwoDeck.atPlayer g.seats (TwoDeck.player player)).graveyard.length ≤ 40 := by
    intro player
    have total := seat_total decks g h player
    omega
  have graves : ∀ i : Fin 2, after.seats[i.val].graveyard.length ≤ 40 := by
    intro i
    rw [(frame.2 i).2.2]
    fin_cases i
    · simpa [input, InteractionStack.popped, TwoDeck.atPlayer, TwoDeck.player] using player_graves .One
    · simpa [input, InteractionStack.popped, TwoDeck.atPlayer, TwoDeck.player] using player_graves .Two
  have controller_grave : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard =
      (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard := by
    cases hp : spell.controller
    · simpa [input, InteractionStack.popped, hp, TwoDeck.atPlayer, TwoDeck.player] using (frame.2 0).2.2
    · simpa [input, InteractionStack.popped, hp, TwoDeck.atPlayer, TwoDeck.player] using (frame.2 1).2.2
  have room : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < 40 := by
    rw [controller_grave]; exact original_room
  have domains : ∀ i : Fin 2, SeatDomain after.seats[i.val] := by
    intro i
    have d := ready i
    exact ⟨d.bound, graves i, d.cards, d.ids, d.toughness, d.unique⟩
  have big : 40 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  have capacity := lt_of_lt_of_le room big
  have postdomains : ∀ grave : alloc.vec.Vec cards.Card,
      grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card] →
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      SeatDomain seated.val[0] ∧ SeatDomain seated.val[1] := by
    intro grave hgrave
    cases hp : spell.controller
    · have hpushed := InteractionDamageComplete.push_domain after.seats[0] (domains 0) spell.card
        (by simpa [hp, TwoDeck.atPlayer, TwoDeck.player] using room) grave
        (by simpa [hp, TwoDeck.atPlayer, TwoDeck.player] using hgrave)
      simpa [hp, actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq] using And.intro hpushed (domains 1)
    · have hpushed := InteractionDamageComplete.push_domain after.seats[1] (domains 1) spell.card
        (by simpa [hp, TwoDeck.atPlayer, TwoDeck.player] using room) grave
        (by simpa [hp, TwoDeck.atPlayer, TwoDeck.player] using hgrave)
      simpa [hp, actorIndex, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq] using And.intro (domains 0) hpushed
  have combat : after.combat = g.combat := by
    have heq := congrArg Game.combat frame.1
    exact heq
  have checked := resolves_full input after spell first second ordinary hc hab he (SpellPhysical.damage_preserved input after spell.targets first second physical effect) capacity postdomains
    (by simpa [combat] using hcs) (by simpa [combat] using hblocks)
  apply WP.spec_mono checked
  intro r hr
  constructor
  ·
    intro p
    have perm := hr.1 p
    rw [effects_conserve input after spell.targets first second effect p] at perm
    have restored : inventory input p ++ (if spell.controller = p then [spell.card] else []) = inventory g p := by
      by_cases hp : spell.controller = p <;>
        simp [inventory, stackCards, input, InteractionStack.popped, hstack, hp, List.append_assoc]
    rw [restored] at perm
    exact perm.trans (h p)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have eq := congrArg Game.next_id frame.1
      exact hr.2.1.trans eq
    · have eq := congrArg Game.stack frame.1
      exact hr.2.2.1.trans eq
    · intro p
      have fields := hr.2.2.2.1 p
      cases p
      · have ef := frame.2 0
        exact ⟨fields.1.trans ef.1, fields.2.trans ef.2.1⟩
      · have ef := frame.2 1
        exact ⟨fields.1.trans ef.1, fields.2.trans ef.2.1⟩
    · have same : objectKeys after = objectKeys input := by
        have seat_ids (before after : Seat) (id : U8) (amount : U16)
            (he : InteractionCreatureTargets.SeatEffect before after id amount) :
            after.board.val.map (fun p => (p.id.val, p.card.val)) = before.board.val.map (fun p => (p.id.val, p.card.val)) := by
          have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => (p.id, p.card))) he.2.2.2.2
          simpa [List.map_map, Function.comp_def, TwoDeck.permanent, InteractionCreatureDamage.marked] using mapped
        have target_ids (g r : Game) (target : Target) (amount : U16)
            (he : InteractionCreatureTargets.Effect g target amount r) : objectKeys r = objectKeys g := by
          cases target with
          | Player p =>
            obtain ⟨life, hl, hr⟩ := he
            subst r
            cases p <;> simp [objectKeys, OpeningTransition.actorIndex, Array.set_val_eq, TwoDeck.atPlayer, TwoDeck.player]
          | Creature id =>
            simp only [InteractionCreatureTargets.Effect] at he
            split at he
            · obtain ⟨s0, s1, hr, h0, h1⟩ := he
              subst r
              simp [objectKeys, Array.set_val_eq, seat_ids _ _ _ _ h0, seat_ids _ _ _ _ h1]
            · subst r; rfl
        cases ht : spell.targets <;> simp only [InteractionEffects.Effects, ht] at effect
        case None => subst after; rfl
        case One target => exact target_ids input after target first effect
        case Two a b =>
          obtain ⟨middle, h1, h2⟩ := effect
          exact (target_ids middle after b second h2).trans (target_ids input middle a first h1)
      rw [← same]
      exact hr.2.2.2.2

@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (physical : SpellPhysical.Physical g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (ordinary : spell.ability = none)
    (hstack : g.stack.val = rest.val ++ [spell]) (first second : U16)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (hd : InteractionEffects.Ready g (first.val + second.val))
    (hcs : g.combat.length ≤ 40)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Conserved decks r ⦄ := by
  apply WP.spec_mono (preserves_full decks g h physical rest spell ordinary hstack first second hab hd hcs hblocks)
  intro r hr
  exact hr.1

@[step] theorem resolver_preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (physical : SpellPhysical.Physical g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (ordinary : spell.ability = none)
    (hstack : g.stack.val = rest.val ++ [spell])
    (hd : ∀ first second, (Mana.facts spell.card).ability = .Damage first second →
      InteractionEffects.Ready g (first.val + second.val))
    (hi : g.next_id.val < 255) (room : g.triggers.pending.length < Usize.max) (hcs : g.combat.length ≤ 40)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (nonalloc : ∀ program, (Mana.facts spell.card).ability = .Spell program → SpellNoAllocation.Program program)
    (programs : ∀ program, (Mana.facts spell.card).ability = .Spell program →
      SpellPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Conserved decks r ⦄ := by
  classical
  by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
  · obtain ⟨first, second, hab⟩ := damage
    exact preserves decks g h physical rest spell ordinary hstack first second hab (hd first second hab) hcs hblocks
  · by_cases typed : ∃ program, (Mana.facts spell.card).ability = .Spell program
    · obtain ⟨program,hab⟩ := typed
      exact SpellResolutionInventory.preserves decks g h rest spell ordinary hstack program hab (nonalloc program hab) physical (programs program hab)
    · apply creature_resolution_preserves decks g h rest spell ordinary hstack _ _ hi room
      · intro first second he
        exact damage ⟨first,second,he⟩
      · intro program he
        exact typed ⟨program,he⟩

/-- Actual second-pass preservation now includes the complete inventory,
    for creatures, legacy damage spells and typed programs under their composition domains. -/
@[step] theorem pass_preserves (decks : Player → cards.Deck) (g : Game)
    (h : Conserved decks g) (physical : SpellPhysical.Physical g) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = true) (hs : 0 < g.stack.length)
    (ordinary : ∀ spell ∈ g.stack.val, spell.ability = none)
    (hd : ∀ spell ∈ g.stack.val, ∀ first second,
      (Mana.facts spell.card).ability = .Damage first second →
      InteractionEffects.Ready g (first.val + second.val))
    (hi : g.next_id.val < 255) (room : g.triggers.pending.length < Usize.max) (hcs : g.combat.length ≤ 40)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (nonalloc : ∀ spell ∈ g.stack.val, ∀ program, (Mana.facts spell.card).ability = .Spell program → SpellNoAllocation.Program program)
    (programs : ∀ rest spell, rest.val ++ [spell] = g.stack.val →
      ∀ program, (Mana.facts spell.card).ability = .Spell program →
        SpellPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Conserved decks r.2 ⦄ := by
  have resolver : ∀ rest spell, rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Conserved decks r ⦄ := by
    intro rest spell he
    have mem : spell ∈ g.stack.val := by rw [← he]; simp
    exact resolver_preserves decks g h physical rest spell (ordinary spell mem) he.symm (hd spell mem) hi room hcs hblocks (nonalloc spell mem) (programs rest spell he)
  exact InteractionPass.resolves_actor_stable g actions (Conserved decks)
    ho hmenu hm hh hp hs resolver (fun _ _ h => h)

#print axioms preserves_full
#print axioms resolver_preserves
end InteractionDamageInventory
