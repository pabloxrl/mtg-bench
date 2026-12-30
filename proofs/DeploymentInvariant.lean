import DeploymentPlain
import LegacyRegistry
import DeploymentAPI
import DeploymentState
import ManaChoices
import InteractionCombatClock
import DeploymentCastState
import SpellResourceAllocation
import SpellInventoryBridge

-- Automatic source selection below is the extracted legacy replay adapter.
-- Runtime pool-payment refinement is in InteractionMana; new casting composition remains separate.

open Aeneas Aeneas.Std mtg_engine

namespace DeploymentInvariant
open DeploymentAPI Deployment Opening OpeningRound OpeningActions OpeningInvariant OpeningTransition

structure Inv (decks : TwoDeck.Player → cards.Deck) (g : Game) : Prop where
  valid : TwoDeck.Valid decks (TwoDeck.abstract g)
  budget : DeploymentState.Budget (TwoDeck.abstract g)
  clock : TwoDeck.LifeClock (TwoDeck.abstract g)
  resources : SpellResource.Budget g
  triggers_empty : g.triggers.pending.val = []
  plain : DeploymentPlain.Plain g
  legacy : ∀ player, LegacyRegistry.Deck (decks player)

theorem plain_at {decks g} (h : Inv decks g) (player : Player)
    (p : Permanent) (hp : p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val) :
    p.token = none ∧ p.plus_one_counters.val = 0 := by
  cases player
  · exact ⟨h.plain.1 0 p hp,Nat.eq_zero_of_le_zero (h.plain.2 0 p hp)⟩
  · exact ⟨h.plain.1 1 p hp,Nat.eq_zero_of_le_zero (h.plain.2 1 p hp)⟩

/-- Constructor inventory and preserved resource credit bound every live object. -/
theorem temporary_bound {decks g} (h : Inv decks g) : SpellTemporaryBounds.Bounded 18 g :=
  SpellResource.bounded _ g (SpellInventoryBridge.conserved h.valid) h.resources

theorem temporary_at {decks g} (h : Inv decks g) (player : Player)
    (p : Permanent) (hp : p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val) :
    SpellTemporaryBounds.Stats 18 p := by
  cases player
  · exact temporary_bound h 0 p hp
  · exact temporary_bound h 1 p hp

theorem abstract_tapped (board : List mtg_engine.Permanent) (ids : List Nat) :
    (tapped board ids).map TwoDeck.permanent =
      DeploymentState.tap (board.map TwoDeck.permanent) ids := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < board.length := by simpa using h1
    have him : i < (board.map TwoDeck.permanent).length := by simpa using hi
    simp only [List.getElem_map, tapped_get board ids i hi,
      DeploymentState.tap_get _ ids i him]
    split <;> rfl

@[simp] theorem card_default (o : Option cards.Card) :
    (o.getD default).val = (o.map UScalar.val).getD 0 := by
  cases o <;> rfl

@[simp] theorem card_at (l : List cards.Card) (i : Nat) :
    (l[i]!).val = (l.map UScalar.val)[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases he : l[i]? <;> rfl

theorem abstract_effect (g : Game) (i : Usize) (land : Bool) (ids : List Nat) (g' : Game)
    (ha : g.actor = g.active) (hi : i.val < (seat g).hand.length)
    (he : Effect g i land ids g') :
    TwoDeck.abstract g' = DeploymentState.deploy (TwoDeck.abstract g) i.val ids land := by
  have tap_nil (b : List TwoDeck.Permanent) : DeploymentState.tap b [] = b := by
    apply List.ext_getElem <;> simp [DeploymentState.tap]
  rcases he with ⟨rfl, rfl, hand, board, next, hh, hb, hn, rfl⟩
  have hic : i.val < (seat g).hand.val.length := by simpa using hi
  have him : i.val < ((seat g).hand.val.map UScalar.val).length := by simpa using hic
  have hcard : ((seat g).hand.val[i.val]!).val = ((seat g).hand.val.map UScalar.val)[i.val]! := by
    rw [getElem!_pos (seat g).hand.val i.val hic, getElem!_pos ((seat g).hand.val.map UScalar.val) i.val him, List.getElem_map]
  cases hp : g.actor <;> have hap := ha.symm.trans hp
  all_goals
    simp only [TwoDeck.abstract, DeploymentState.deploy]
    congr 1
    all_goals try simp only [hp, hap]
    funext p
    cases p <;>
      simp [TwoDeck.seat, TwoDeck.atPlayer, TwoDeck.player, seat, OpeningRound.get,
        actorFin, actorIndex, hp, hap, Array.set_val_eq, hh, hb, hn,
        DeploymentState.deploySeat, abstract_tapped, entry, TwoDeck.permanent,
        List.eraseIdx_map, card_at, card_default, hcard, tap_nil, spells.Temporary.NONE, keywords.Keywords.NONE]

theorem opening_budget {decks g} (h : OpeningInvariant.Inv decks g) :
    DeploymentState.Budget (TwoDeck.abstract g) := by
  have h0 := h.seats 0
  have h1 := h.seats 1
  have hb0 := h0.board
  have hg0 := h0.graveyard
  have hb1 := h1.board
  have hg1 := h1.graveyard
  simp [OpeningRound.get] at hb0 hg0 hb1 hg1
  unfold DeploymentState.Budget DeploymentState.used
  simp [TwoDeck.abstract, TwoDeck.seat, TwoDeck.atPlayer, OpeningRound.get,
    h.nextId, hb0, hg0, hb1, hg1]

theorem from_opening {decks g} (h : OpeningInvariant.Inv decks g)
    (legacy : ∀ i, LegacyRegistry.Deck (decks i)) :
    Inv (fun p => deckWhite (decks (finPlayer p))) g := by
  refine ⟨OpeningInvariant.valid h, opening_budget h, ?_, SpellResource.opening decks g h,h.triggers_empty,DeploymentPlain.opening h,fun p => legacy (finPlayer p)⟩
  apply (AdvancedClock.abstract_clock g).mpr
  refine ⟨InteractionCombatClock.from_legacy g (AdvancedClock.initial g ?_), h.first_snapshot⟩
  intro p
  cases p
  · simpa [AdvancedResolve.seatAt, TwoDeck.atPlayer, TwoDeck.player, OpeningRound.get] using (h.seats 0).life
  · simpa [AdvancedResolve.seatAt, TwoDeck.atPlayer, TwoDeck.player, OpeningRound.get] using (h.seats 1).life

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : ∀ i, LegacyRegistry.Deck (get decks i)) :
    Game.new seed decks ⦃ g => Inv (fun p => deckWhite (get decks (finPlayer p))) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact from_opening h legacy

theorem hand_registered {decks g} (h : Inv decks g) (player : TwoDeck.Player)
    (card : Nat) (member : card ∈ ((TwoDeck.abstract g).seats player).hand) : card < 52 := by
  exact LegacyRegistry.abstract_card_bound (decks player) (h.legacy player) card
    ((h.valid.1 player).1.mem_iff.mp (by simp [TwoDeck.allCards,member]))

theorem domain {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (ho : g.outcome = none) : Domain g := by
  have sv := h.valid.1 (TwoDeck.player g.actor)
  have holder : g.priority.holder = g.actor := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,owner,_⟩
    have he := (owner (by rcases hp with hp | hp <;> simp [TwoDeck.abstract, TwoDeck.phase, hp])
      (by rcases hp with hp | hp <;> simp [TwoDeck.abstract, TwoDeck.phase, hp])).2
    have he' : TwoDeck.player g.actor = TwoDeck.player g.priority.holder := by
      rcases hp with hp | hp <;> simpa [TwoDeck.abstract, TwoDeck.phase, hp] using he
    cases ha : g.actor <;> cases hb : g.priority.holder <;> simp_all [TwoDeck.player]
  have boards : ∀ p, (TwoDeck.atPlayer g.seats p).board.length ≤ 40 := by
    intro p
    simpa [TwoDeck.abstract, TwoDeck.seat] using (h.valid.1 p).2.2.2.2.2.1
  have cards : ∀ player, ∀ p ∈ (TwoDeck.atPlayer g.seats player).board.val, p.card.val < 52 := by
    intro player p hp
    exact ((h.valid.1 player).2.2.2.2.2.2 (TwoDeck.permanent p) (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
  refine ⟨hp,point,ho,holder,?_,?_,?_,?_,?_,?_,?_,?_,h.triggers_empty⟩
  · simpa [TwoDeck.abstract, TwoDeck.seat] using sv.2.2.1
  · intro c hc
    apply hand_registered h (TwoDeck.player g.actor)
    exact List.mem_map.mpr ⟨c,by simpa using hc,rfl⟩
  · simpa using boards (TwoDeck.player g.actor)
  · simpa using cards (TwoDeck.player g.actor)
  · intro i; fin_cases i
    · exact boards .one
    · exact boards .two
  · intro i; fin_cases i
    · exact cards .one
    · exact cards .two
  · simpa [TwoDeck.abstract] using DeploymentState.stack_bound h.valid
  · intro i p hp q hq same
    have ids := h.valid.2.1
    have mapped : (g.seats[i.val].board.val.map (fun p => p.id.val)).Nodup := by
      fin_cases i
      · simpa [TwoDeck.boardIds,TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer,List.map_map,Function.comp_def,TwoDeck.permanent] using (List.nodup_append.mp ids).1
      · simpa [TwoDeck.boardIds,TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer,List.map_map,Function.comp_def,TwoDeck.permanent] using (List.nodup_append.mp ids).2.1
    exact List.inj_on_of_nodup_map mapped hp hq (congrArg UScalar.val same)

theorem id_capacity {decks g} (h : Inv decks g) (ha : g.actor = g.active)
    (i : Usize) (hi : i.val < (seat g).hand.length) : g.next_id.val < 80 := by
  apply DeploymentState.capacity h.valid h.budget
  simpa [TwoDeck.abstract, TwoDeck.seat, ← ha] using hi

theorem sorcery_owner {decks g} (h : Inv decks g)
    (timing : InteractionGameCastMenu.sorcery g = true) :
    g.actor = g.active ∧ g.stack.val = [] := by
  have active := h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change TwoDeck.player g.priority.active = TwoDeck.player g.active at active
  simp only [InteractionGameCastMenu.sorcery, Bool.and_eq_true, decide_eq_true_eq] at timing
  have owner := timing.1.1.2
  have eq : g.actor = g.priority.active := by
    cases a : g.actor <;> cases b : g.priority.active <;> simp_all [InteractionPriority.same]
  refine ⟨eq.trans ?_, timing.1.2⟩
  cases a : g.priority.active <;> cases b : g.active <;> simp_all [TwoDeck.player]

theorem preserves {decks g} (h : Inv decks g) (d : Domain g)
    (i : Usize) (land : Bool) (ids : List Nat) (g' : Game)
    (ha : g.actor = g.active) (empty : g.stack.val = [])
    (hi : i.val < (seat g).hand.length) (card : (seat g).hand.val[i.val]!.val < 52)
    (land_card : TwoDeck.land (seat g).hand.val[i.val]!.val)
    (he : Effect g i land ids g') : Inv decks g' := by
  have hab := abstract_effect g i land ids g' ha hi he
  constructor
  · rw [hab]
    apply DeploymentState.valid_preserved h.valid h.budget
    · rcases d.phase with hp | hp <;> simp [TwoDeck.abstract, TwoDeck.phase, hp]
    · simp [TwoDeck.abstract, d.outcome]
    · simpa [TwoDeck.abstract, TwoDeck.seat, ← ha] using hi
    · simp [TwoDeck.abstract, empty]
    · simpa [TwoDeck.abstract, TwoDeck.seat, ← ha, card_at] using card
    · exact Or.inl (by simpa [TwoDeck.abstract,TwoDeck.seat,← ha,card_at] using land_card)
  · rw [hab]
    exact DeploymentState.budget_preserved _ _ _ _ h.budget
  · rw [hab]
    exact DeploymentState.clock_preserved _ _ _ _ h.clock
  · obtain ⟨_,_,hand,board,next,hh,hb,hn,frame⟩ := he
    rw [frame]
    have added := SpellResourceAllocation.allocated g g.actor {seat g with hand,board}
      (entry g (seat g).hand.val[i.val]!) h.resources
      (by simp only [seat_at]) (by simpa only [seat_at] using hb) rfl
    exact SpellResourceAllocation.seats_eq _ _ added rfl
  · obtain ⟨_,_,hand,board,next,hh,hb,hn,frame⟩ := he
    rw [frame]
    exact h.triggers_empty
  · exact DeploymentPlain.land h.plain he
  · exact h.legacy

theorem play_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (ho : g.outcome = none) (i : Usize) (hm : Action.PlayLand i ∈ DeploymentMenus.menu g) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧
      Inv decks r.2 ∧ Effect g i true [] r.2 ⦄ := by
  have d := domain h hp point ho
  obtain ⟨timing,c,lookup,land,unused⟩ :=
    (DeploymentMenus.play_mem g i (by simpa using d.hand_bound) (domain_membership g d)).mp hm
  have hi := (List.getElem?_eq_some_iff.mp lookup).1
  have card := d.hand_cards c (by simpa using List.mem_of_getElem? lookup)
  have land_card := (InteractionLandMenu.land_iff c card).mp land
  have selected_card : (seat g).hand.val[i.val]! = c := by
    simp only [List.getElem!_eq_getElem?_getD, activation_seat] at lookup ⊢
    rw [lookup]; rfl
  obtain ⟨ha,empty⟩ := sorcery_owner h timing
  apply WP.spec_mono (play_land g d i (id_capacity h ha i (by simpa using hi)) hm)
  rintro ⟨result, g'⟩ ⟨hr, he⟩
  exact ⟨hr, preserves h d i true [] g' ha empty (by simpa using hi) (by rwa [selected_card]) (by rwa [selected_card]) he, he⟩

theorem abstract_cast (g : Game) (i : Usize) (payment : interaction.ManaPool)
    (targets : Targets) (r : Game) (he : CastEffect g i payment targets r) :
    ∃ next, TwoDeck.abstract r = DeploymentCastState.cast (TwoDeck.abstract g) i.val
      (TwoDeck.targets targets) (InteractionMana.amounts next) := by
  obtain ⟨hand,stack,next,paid,hh,hs,rfl⟩ := he
  refine ⟨next, ?_⟩
  cases hp : g.actor
  all_goals
    simp only [TwoDeck.abstract, DeploymentCastState.cast]
    congr 1
    all_goals try (simp [hp, TwoDeck.player, hs, card_at, TwoDeck.seat, seat, actorFin, actorIndex, OpeningRound.get, TwoDeck.atPlayer])
    all_goals
      funext p
      cases p <;> simp [TwoDeck.seat, TwoDeck.atPlayer, TwoDeck.player, seat,
        OpeningRound.get, actorFin, actorIndex, hp, Array.set_val_eq, hh,
        DeploymentCastState.castSeat, List.eraseIdx_map, InteractionMana.amounts]

theorem eligible_nonland (c : cards.Card) (timing : Bool) (hc : c.val < 52)
    (he : InteractionCastTiming.eligible c timing = true) : ¬TwoDeck.land c.val := by
  intro hl
  have land := (InteractionLandMenu.land_iff c hc).mpr hl
  cases kind : (Mana.facts c).card_type <;>
    simp [InteractionLandMenu.land,InteractionCastTiming.eligible,kind] at land he

theorem cast_preserves {decks g} (h : Inv decks g) (d : Domain g)
    (i : Usize) (payment : interaction.ManaPool) (targets : Targets) (r : Game)
    (hi : i.val < (seat g).hand.val.length)
    (eligible : InteractionCastTiming.eligible (seat g).hand.val[i.val]! (InteractionGameCastMenu.sorcery g) = true)
    (he : CastEffect g i payment targets r) : Inv decks r := by
  obtain ⟨next,frame⟩ := abstract_cast g i payment targets r he
  have card : (seat g).hand.val[i.val]!.val < 52 :=
    d.hand_cards _ (by simpa [hi] using List.getElem_mem hi)
  have nonland := eligible_nonland _ _ card eligible
  constructor
  · rw [frame]
    apply DeploymentCastState.valid_preserved h.valid
    · rcases d.phase with hp | hp <;> simp [TwoDeck.abstract, TwoDeck.phase, hp]
    · simp [TwoDeck.abstract, d.outcome]
    · simpa [TwoDeck.abstract, TwoDeck.seat] using hi
    · simpa [TwoDeck.abstract, TwoDeck.seat, card_at] using card
    · simpa [TwoDeck.abstract, TwoDeck.seat, card_at] using nonland
  · rw [frame]; exact DeploymentCastState.budget_preserved _ _ _ _ h.budget
  · rw [frame]; exact DeploymentCastState.clock_preserved _ _ _ _ h.clock
  · obtain ⟨hand,stack,next,paid,hh,hs,rfl⟩ := he
    rcases h.resources with ⟨positive,power,toughness⟩
    constructor
    · cases hp : g.actor <;>
        simpa [SpellResource.objects,actorIndex,seat,OpeningRound.get,actorFin,hp,Array.set_val_eq] using positive
    · cases hp : g.actor <;>
        simpa [SpellResource.power,SpellResource.objects,SpellResource.graveCredit,
          actorIndex,seat,OpeningRound.get,actorFin,hp,Array.set_val_eq] using power
    · cases hp : g.actor <;>
        simpa [SpellResource.toughness,SpellResource.objects,SpellResource.graveCredit,
          actorIndex,seat,OpeningRound.get,actorFin,hp,Array.set_val_eq] using toughness
  · obtain ⟨hand,stack,next,paid,hh,hs,rfl⟩ := he
    exact h.triggers_empty
  · exact DeploymentPlain.cast h.plain he
  · exact h.legacy

/-- The actual committed cast preserves the game invariant in a live priority
    window, including combat. Target and payment commitments come from CastEffect. -/
theorem priority_cast_preserves {decks g} (h : Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (i : Usize) (payment : interaction.ManaPool) (targets : Targets) (r : Game)
    (hi : i.val < (seat g).hand.val.length)
    (eligible : InteractionCastTiming.eligible (seat g).hand.val[i.val]! (InteractionGameCastMenu.sorcery g) = true)
    (he : CastEffect g i payment targets r) : Inv decks r := by
  obtain ⟨next,frame⟩ := abstract_cast g i payment targets r he
  have card : (seat g).hand.val[i.val]!.val < 52 := by
    apply hand_registered h (TwoDeck.player g.actor)
    exact List.mem_map.mpr ⟨_, by simpa [hi] using List.getElem_mem hi, rfl⟩
  have nonland := eligible_nonland _ _ card eligible
  constructor
  · rw [frame]
    apply DeploymentCastState.priority_valid h.valid
    · cases hp : g.phase <;> simp_all [TwoDeck.abstract, TwoDeck.phase]
    · cases hp : g.phase <;> cases hw : g.priority_point <;>
        simp_all [InteractionInvariant.HasPriority, TwoDeck.abstract, TwoDeck.phase]
    · simp [TwoDeck.abstract, live]
    · simpa [TwoDeck.abstract, TwoDeck.seat] using hi
    · simpa [TwoDeck.abstract, TwoDeck.seat, card_at] using card
    · simpa [TwoDeck.abstract, TwoDeck.seat, card_at] using nonland
  · rw [frame]; exact DeploymentCastState.budget_preserved _ _ _ _ h.budget
  · rw [frame]; exact DeploymentCastState.clock_preserved _ _ _ _ h.clock
  · obtain ⟨hand,stack,next,paid,hh,hs,rfl⟩ := he
    rcases h.resources with ⟨positive,power,toughness⟩
    constructor
    · cases hp : g.actor <;>
        simpa [SpellResource.objects,actorIndex,seat,OpeningRound.get,actorFin,hp,Array.set_val_eq] using positive
    · cases hp : g.actor <;>
        simpa [SpellResource.power,SpellResource.objects,SpellResource.graveCredit,
          actorIndex,seat,OpeningRound.get,actorFin,hp,Array.set_val_eq] using power
    · cases hp : g.actor <;>
        simpa [SpellResource.toughness,SpellResource.objects,SpellResource.graveCredit,
          actorIndex,seat,OpeningRound.get,actorFin,hp,Array.set_val_eq] using toughness
  · obtain ⟨hand,stack,next,paid,hh,hs,rfl⟩ := he
    exact h.triggers_empty
  · exact DeploymentPlain.cast h.plain he
  · exact h.legacy

theorem cast_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (ho : g.outcome = none) (i : Usize) (payment : interaction.ManaPool)
    (hm : Action.CastPaid i payment ∈ DeploymentMenus.menu g) :
    Game.apply g g.actor (.CastPaid i payment) ⦃ r => r.1 = .Ok () ∧
      Inv decks r.2 ∧ CastEffect g i payment .None r.2 ⦄ := by
  have d := domain h hp point ho
  have selected := (DeploymentMenus.cast_mem g i payment (domain_membership g d)).mp hm
  obtain ⟨hi,eligible,payable,nondamage⟩ := InteractionCastSelection.paid _ _ _ _ _ i payment selected
  apply WP.spec_mono (cast_creature g d i payment hm)
  rintro ⟨result,r⟩ ⟨ok,he⟩
  exact ⟨ok, cast_preserves h d i payment .None r (by simpa using hi) (by simpa using eligible) he, he⟩

theorem targeted_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (ho : g.outcome = none) (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (hm : Action.CastTargeted i payment targets ∈ DeploymentMenus.menu g) :
    Game.apply g g.actor (.CastTargeted i payment targets) ⦃ r => r.1 = .Ok () ∧
      Inv decks r.2 ∧ CastEffect g i payment targets r.2 ⦄ := by
  have d := domain h hp point ho
  have selected := (DeploymentMenus.targeted_mem g i payment targets (domain_membership g d)).mp hm
  obtain ⟨hi,eligible,payable,rest⟩ := InteractionCastSelection.targeted _ _ _ _ _ i payment targets selected.1
  apply WP.spec_mono (cast_targeted g d i payment targets hm)
  rintro ⟨result,r⟩ ⟨ok,he⟩
  exact ⟨ok, cast_preserves h d i payment targets r (by simpa using hi) (by simpa using eligible) he, he⟩

/-- The legacy scalar-mana abstraction is confined to the original monochrome
    decks. Mixed-color fixtures use explicit pool/payment semantics. -/
def Monochrome (deck : cards.Deck) : Prop :=
  deck ≠ .SpellFixture ∧ deck ≠ .ActivatedFixture ∧ LegacyRegistry.Deck deck

set_option maxHeartbeats 3000000 in
theorem deck_color (white : mtg_engine.cards.Deck) (mono : Monochrome white)
    (c : cards.Card) (hc : c.val ∈ TwoDeck.deck white) :
    (Mana.facts c).color = TwoDeck.deckColor white := by
  have hbound := LegacyRegistry.abstract_card_bound white mono.2.2 c.val hc
  have hfinite : ∀ deck : cards.Deck, Monochrome deck → ∀ i : Fin 52,
      i.val ∈ TwoDeck.deck deck → ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
        f.color = TwoDeck.deckColor deck := by
    intro deck mono i member f facts
    cases deck <;> simp only [Monochrome,LegacyRegistry.Deck,ne_eq,not_true_eq_false,false_and,and_false] at mono <;> try contradiction
    all_goals fin_cases i <;>
      simp [TwoDeck.deck,TwoDeck.deckColor,cards.Card.facts,cards.CATALOG,Array.index_usize] at member facts ⊢
    all_goals subst f; decide +kernel
  exact hfinite white mono ⟨c.val,hbound⟩ hc (Mana.facts c) (Mana.catalog_facts_refines c hbound)

theorem seat_monocolor (white : mtg_engine.cards.Deck) (mono : Monochrome white) (s : Seat) {stacked : List Nat} (h : TwoDeck.seatValid white (TwoDeck.seat s) stacked) :
    ManaChoices.Monocolor s.board.val (TwoDeck.deckColor white) := by
  intro p hp _
  apply deck_color white mono p.card
  apply h.1.mem_iff.mp
  simp only [TwoDeck.allCards, TwoDeck.seat, List.mem_append]
  apply Or.inl
  repeat apply Or.inr
  exact List.mem_map.mpr ⟨TwoDeck.permanent p, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩

theorem monocolor {decks g} (h : Inv decks g)
    (mono : Monochrome (decks (TwoDeck.player g.active))) :
    ManaChoices.Monocolor (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val
      (TwoDeck.deckColor (decks (TwoDeck.player g.active))) := by
  apply seat_monocolor _ mono
  exact h.valid.1 (TwoDeck.player g.active)

theorem choices_valid {decks g} (h : Inv decks g)
    (mono : Monochrome (decks (TwoDeck.player g.active)))
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (c : cards.Card) (hc : c ∈ (seat g).hand.val) :
    Game.legacy_payment g c ⦃ r => ManaChoices.ChoiceEquivalence g c
      (TwoDeck.deckColor (decks (TwoDeck.player g.active))) r ⦄ := by
  have sv := h.valid.1 (TwoDeck.player g.actor)
  have card : c.val < 52 := hand_registered h (TwoDeck.player g.actor) c.val
    (List.mem_map.mpr ⟨c, by simpa using hc, rfl⟩)
  apply ManaChoices.payment_choice_refines g c card
  · simpa [TwoDeck.abstract, TwoDeck.seat] using (h.valid.1 (TwoDeck.player g.active)).2.2.2.2.2.1
  · intro p member
    exact ((h.valid.1 (TwoDeck.player g.active)).2.2.2.2.2.2 _
      (List.mem_map.mpr ⟨p,member,rfl⟩)).1
  · exact monocolor h mono

end DeploymentInvariant
