import InteractionStack
import OpeningInvariant

open Aeneas Aeneas.Std mtg_engine

namespace InteractionInvariant

def HasPriority (g : Game) : Prop :=
  g.priority_point.isSome ∨ g.phase = .Main1 ∨ g.phase = .Main2

/-- The window's active player agrees with the turn; whenever priority is
    available, its holder is exactly the player making the decision. -/
structure Protocol (g : Game) : Prop where
  active : g.priority.active = g.active
  owner : HasPriority g → g.priority.holder = g.actor

/-- Opening/mulligan invariants already initialize the priority fields. -/
theorem opening (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g) : Protocol g := by
  constructor
  · rw [h.priority]
  · intro hp
    rw [h.priority]
    have stage := h.stage
    have point := h.point
    cases hf : g.phase <;> simp_all [HasPriority, OpeningInvariant.Stage]

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Protocol g ⦄ := by
  step with OpeningInvariant.initialized seed decks as ⟨g, hg⟩
  exact opening (OpeningRound.get decks) g hg

/-- Every new runtime priority window restores active-player ownership. -/
theorem open_window (g : Game) (point : PriorityPoint) :
    Game.open_priority g point ⦃ r => Protocol r ⦄ := by
  simp only [Game.open_priority, InteractionPriority.new_refines, bind_ok, WP.spec_ok]
  exact ⟨rfl, fun _ => rfl⟩

/-- Clearing the pass history does not change turn or decision ownership. -/
theorem acted (g : Game) (h : Protocol g) :
    Protocol {g with priority := {g.priority with passed := false}} := by
  exact ⟨h.active, h.owner⟩

/-- Explicit first-pass behavior preserves the protocol while changing holder. -/
theorem waiting (g : Game) (h : Protocol g) :
    Protocol {g with actor := InteractionPriority.other g.actor, priority := {g.priority with holder := InteractionPriority.other g.actor, passed := true}} := by
  exact ⟨h.active, fun _ => rfl⟩

@[step] theorem pass_preserves (g : Game) (h : Protocol g)
    (empty : g.triggers.pending.val = []) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hh : g.priority.holder = g.actor)
    (hp : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Protocol r.2 ⦄ := by
  rw [InteractionPass.waiting g actions ho hmenu hm hh hp]
  rw [WP.spec_ok]
  exact ⟨rfl, waiting g h⟩

/-- Actual mana abilities preserve decision ownership and turn consistency;
    their source and menu conditions are still supplied by the legality layer. -/
@[step] theorem mana_preserves (g : Game) (h : Protocol g)
    (empty : g.triggers.pending.val = []) (point : HasPriority g)
    (id : U8) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.ActivateMana id ∈ actions.val)
    (hb : (InteractionActivation.seat g).board.length ≤ 40)
    (hc : ∀ p ∈ (InteractionActivation.seat g).board.val, p.card.val < 34)
    (hu : ∀ p ∈ (InteractionActivation.seat g).board.val,
      ∀ q ∈ (InteractionActivation.seat g).board.val, p.id = q.id → p = q)
    (hsource : Action.ActivateMana id ∈ InteractionManaMenu.menu
      (InteractionActivation.pool g) (InteractionActivation.seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ Protocol r.2 ⦄ := by
  have checked := InteractionActivation.activates g id actions ho (h.owner point) hmenu hm hb hc hu hsource
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, n, p, next, hfind, hid, hamount, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  exact ⟨h.active, h.owner⟩

/-- Actual targeted casts preserve protocol ownership after committing payment
    and targets to the stack. -/
@[step] theorem targeted_cast_preserves (g : Game) (h : Protocol g)
    (empty : g.triggers.pending.val = []) (point : HasPriority g)
    (hand : Usize) (payment next : interaction.ManaPool) (targets : Targets)
    (actions : alloc.vec.Vec Action) (ho : g.outcome = none)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastTargeted hand payment targets ∈ actions.val)
    (hh : (InteractionActivation.seat g).hand.length ≤ 40)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (hc : ((InteractionActivation.seat g).hand.val[hand.val]'hi).val < 37)
    (hs : g.stack.length ≤ 80)
    (hpay : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r => r.1 = .Ok () ∧ Protocol r.2 ⦄ := by
  have checked := InteractionCasting.targeted_cast g hand payment next targets actions
    ho (h.owner point) hmenu hm hh hi (by omega) hs hpay
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, remaining, stack, hremaining, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  exact ⟨h.active, h.owner⟩

@[step] theorem creature_cast_preserves (g : Game) (h : Protocol g)
    (empty : g.triggers.pending.val = []) (point : HasPriority g)
    (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action) (ho : g.outcome = none)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.CastPaid hand payment ∈ actions.val)
    (hh : (InteractionActivation.seat g).hand.length ≤ 40)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (hc : ((InteractionActivation.seat g).hand.val[hand.val]'hi).val < 37)
    (hs : g.stack.length ≤ 80)
    (hpay : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'hi)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r => r.1 = .Ok () ∧ Protocol r.2 ⦄ := by
  have checked := InteractionCasting.creature_cast g hand payment next actions
    ho (h.owner point) hmenu hm hh hi (by omega) hs hpay
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, remaining, stack, hremaining, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  exact ⟨h.active, h.owner⟩

theorem resolver_control (g r : Game) (spell : StackSpell)
    (he : InteractionResolver.ResultSpec g spell r) :
    r.active = g.active ∧ r.priority = g.priority := by
  unfold InteractionResolver.ResultSpec at he
  cases hab : (Mana.facts spell.card).ability
  case Damage first second =>
    simp only [hab] at he
    obtain ⟨pruned, hr, ha, hs, hm, hp, stable⟩ := he
    subst r
    simp only [InteractionDamageResolution.finish]
    split_ifs <;> exact ⟨ha, hp⟩
  all_goals
    simp only [hab] at he
    obtain ⟨board, next, hn, hb, hr⟩ := he
    subst r
    exact ⟨rfl, rfl⟩

/-- The actual resolving-pass transition restores the active player's priority
    and preserves the initialized protocol, including terminal life results. -/
@[step] theorem resolving_pass_preserves (g : Game) (h : Protocol g)
    (empty : g.triggers.pending.val = [])
    (point : HasPriority g) (actions : alloc.vec.Vec Action)
    (ho : g.outcome = none) (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Pass ∈ actions.val) (hp : g.priority.passed = true)
    (hs : 0 < g.stack.length)
    (ordinary : ∀ spell ∈ g.stack.val, spell.ability = none)
    (hc : ∀ spell ∈ g.stack.val, spell.card.val < 37)
    (hd : ∀ spell ∈ g.stack.val, ∀ first second,
      (Mana.facts spell.card).ability = .Damage first second →
      InteractionEffects.Ready g (first.val + second.val))
    (hg : ∀ i : Fin 2, g.seats[i.val].graveyard.length < 40)
    (hb : ∀ player, (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.length < Usize.max)
    (hi : g.next_id.val < 255) (hcs : g.combat.length ≤ 40)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Protocol r.2 ⦄ := by
  have checked := InteractionStack.resolves g actions empty ho hmenu hm (h.owner point)
    hp hs ordinary hc hd hg hb hi hcs hblocks
  apply WP.spec_mono checked
  intro r hr
  obtain ⟨hok, resolved, rest, spell, hrest, hspec, he⟩ := hr
  obtain ⟨ha, hp⟩ := resolver_control (InteractionStack.popped g rest) resolved spell hspec
  refine ⟨hok, ?_⟩
  rw [he]
  constructor
  · simpa only [hp, InteractionStack.popped, ha] using h.active
  · intro _
    simpa only [hp, InteractionStack.popped, ha] using h.active

/-- The actual constructor initializes the resolver's battlefield/arithmetic
    domains, empty stack/combat and fresh identity counter. Preservation of
    the numeric domains through gameplay is still a separate obligation. -/
@[step] theorem initial_domains (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Protocol g ∧ InteractionEffects.Ready g 65535 ∧
      (∀ i : Fin 2, g.seats[i.val].graveyard.length < 40) ∧
      g.next_id.val = 0 ∧ g.stack.val = [] ∧ g.combat.val = [] ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  refine ⟨opening (OpeningRound.get decks) g h, ?_, ?_, h.nextId, h.stack, h.combat⟩
  · intro i
    have hb := (h.seats i).board
    simp only [OpeningRound.get] at hb
    change InteractionEffects.BoardReady (g.seats.val[i.val]'(by scalar_tac)).board 65535
    have length : (g.seats.val[i.val]'(by scalar_tac)).board.length = 0 := by
      change (g.seats.val[i.val]'(by scalar_tac)).board.val.length = 0
      rw [hb]
      rfl
    constructor
    · omega
    all_goals intro p hp; simp [hb] at hp
  · intro i
    have hg := (h.seats i).graveyard
    simp only [OpeningRound.get] at hg
    change (g.seats.val[i.val]'(by scalar_tac)).graveyard.val.length < 40
    rw [hg]
    decide

end InteractionInvariant
