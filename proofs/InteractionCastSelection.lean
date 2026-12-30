import InteractionComposition
import SpellMenuMembership

open Aeneas Aeneas.Std mtg_engine
namespace InteractionCastSelection
open InteractionActivation InteractionMana InteractionHandCastMenu

/-- Menu membership guarantees that the explicit payment succeeds in the
    actual runtime payment function; no caller-supplied success equation. -/
theorem payment (pool payment : interaction.ManaPool) (cost : registry.ManaCost)
    (h : Payable cost pool payment) :
    ∃ next, interaction.ManaPool.pay pool cost payment = .ok (some next) := by
  obtain ⟨result, he, hr⟩ := InteractionEffects.exact_result _ _ (pay_accepts_iff pool payment cost)
  have accepted := hr.mpr h
  cases result with
  | none => simp at accepted
  | some next => exact ⟨next, he⟩

theorem paid (hand : List cards.Card) (pool : interaction.ManaPool) (timing : Bool)
    (targets : List Target) (count : Nat) (i : Usize) (pay : interaction.ManaPool)
    (h : HandAction hand pool timing targets count (.CastPaid i pay)) :
    i.val < hand.length ∧ InteractionCastTiming.eligible hand[i.val]! timing = true ∧
      Payable (Mana.facts hand[i.val]!).cost pool pay ∧
      ∀ a b, (Mana.facts hand[i.val]!).ability ≠ .Damage a b := by
  obtain ⟨index, hb, hi, eligible, offer, payable, member⟩ := h
  unfold InteractionCardCastMenu.cardChoices at member
  cases hab : (Mana.facts hand[index.val]!).ability <;> simp only [hab] at member
  case Damage a b =>
    simp [InteractionSpellCastMenu.casts, InteractionTargetMenu.choices,
      InteractionTargetMenu.seconds] at member
    split at member <;> simp_all
  case Spell program =>
    cases ht : program.targets <;> simp only [ht] at member
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Action.CastPaid.injEq] at member
      obtain ⟨rfl,rfl⟩ := member
      refine ⟨hi,eligible,payable,?_⟩
      intro a b impossible
      rw [hab] at impossible
      cases impossible
    all_goals
      simp [InteractionSpellCastMenu.casts,InteractionTargetMenu.choices,
        InteractionTargetMenu.seconds,SpellCastMenu.two] at member
  all_goals
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Action.CastPaid.injEq] at member
    obtain ⟨rfl, rfl⟩ := member
    refine ⟨hi, eligible, payable, ?_⟩
    intro a b impossible
    rw [hab] at impossible
    cases impossible

def Announced (two : Bool) (available : List Target) : Targets → Prop
  | .None => False
  | .One a => two = false ∧ a ∈ available
  | .Two a b => two = true ∧ a ∈ available ∧ b ∈ available ∧ a ≠ b

theorem targeted_choice (index i : Usize) (offer pay : interaction.ManaPool)
    (two : Bool) (available : List Target) (targets : Targets)
    (member : Action.CastTargeted i pay targets ∈ InteractionSpellCastMenu.casts index two available [offer]) :
    index = i ∧ offer = pay ∧ Announced two available targets := by
  simp only [InteractionSpellCastMenu.casts,List.flatMap_cons,List.flatMap_nil,List.append_nil] at member
  obtain ⟨first,hfirst,chosen⟩ := (InteractionTargetMenu.choices_member index offer two available _).mp member
  cases ht : two
  · simp only [ht,Bool.false_eq_true,↓reduceIte,Action.CastTargeted.injEq] at chosen
    obtain ⟨rfl,rfl,rfl⟩ := chosen
    exact ⟨rfl,rfl,rfl,hfirst⟩
  · simp only [ht,↓reduceIte] at chosen
    obtain ⟨second,hsecond,different,chosen⟩ := chosen
    simp only [Action.CastTargeted.injEq] at chosen
    obtain ⟨rfl,rfl,rfl⟩ := chosen
    exact ⟨rfl,rfl,rfl,hfirst,hsecond,different⟩

theorem targeted (hand : List cards.Card) (pool : interaction.ManaPool) (timing : Bool)
    (available : List Target) (count : Nat) (i : Usize) (pay : interaction.ManaPool) (targets : Targets)
    (h : HandAction hand pool timing available count (.CastTargeted i pay targets)) :
    i.val < hand.length ∧ InteractionCastTiming.eligible hand[i.val]! timing = true ∧
      Payable (Mana.facts hand[i.val]!).cost pool pay ∧
      ∃ two, Announced two available targets := by
  obtain ⟨index,hb,hi,eligible,offer,payable,member⟩ := h
  unfold InteractionCardCastMenu.cardChoices at member
  cases hab : (Mana.facts hand[index.val]!).ability <;> simp only [hab] at member
  all_goals try (simp at member)
  case Damage a b =>
    obtain ⟨rfl,rfl,announced⟩ := targeted_choice index i offer pay (b != 0#u16) available targets member
    exact ⟨hi,eligible,payable,_,announced⟩
  case Spell program =>
    cases ht : program.targets <;> simp only [ht] at member
    · simp at member
    all_goals
      obtain ⟨rfl,rfl,announced⟩ := targeted_choice index i offer pay _ available targets member
      exact ⟨hi,eligible,payable,_,announced⟩

def IsSpell : Action → Prop
  | .CastPaid _ _ | .CastTargeted _ _ _ => True
  | _ => False

theorem land_shape (played : Bool) (hand : List cards.Card) (n : Nat) (action : Action)
    (h : action ∈ InteractionLandMenu.menu played hand n) : ∃ i, action = .PlayLand i := by
  simp only [InteractionLandMenu.menu, List.mem_flatMap] at h
  obtain ⟨index, hb, member⟩ := h
  unfold InteractionLandMenu.choice at member
  split at member
  · simp at member
  · split at member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      exact ⟨_, member⟩
    · simp at member

theorem mana_shape (pool : interaction.ManaPool) (board : List Permanent) (action : Action)
    (h : action ∈ InteractionManaMenu.menu pool board) : ∃ id, action = .ActivateMana id := by
  simp only [InteractionManaMenu.menu, List.mem_flatMap] at h
  obtain ⟨p, hp, member⟩ := h
  split at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    exact ⟨_, member⟩
  · simp at member

theorem member_spell (g : Game) (action : Action) (kind : IsSpell action)
    (h : InteractionMainMenu.Member g action) :
    HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
      (InteractionTargetPool.targets g) (seat g).hand.length action := by
  rcases h with land | cast | mana | pass | concede
  · obtain ⟨i, rfl⟩ := land_shape _ _ _ _ land.2
    exact False.elim kind
  · exact cast
  · obtain ⟨id, rfl⟩ := mana_shape _ _ _ mana
    exact False.elim kind
  · subst action; exact False.elim kind
  · subst action; exact False.elim kind

theorem expanded_member_spell (g : Game) (action : Action) (kind : IsSpell action)
    (member : SpellMenuMembership.Member g action) :
    HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
      (InteractionTargetPool.targets g) (seat g).hand.length action := by
  apply member_spell g action kind
  apply SpellMenuMembership.ordinary g action member
  intro id payment targets eq
  subst action
  exact kind

theorem legal_spell (decks : Player → cards.Deck) (g : Game) (h : InteractionComposition.Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (action : Action) (kind : IsSpell action) (member : action ∈ actions.val) :
    HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
      (InteractionTargetPool.targets g) (seat g).hand.length action := by
  have checked := InteractionComposition.legal_menu decks g h live priority
  rw [menu, WP.spec_ok] at checked
  rw [checked.2] at member
  exact expanded_member_spell g action kind (SpellMenuMembership.member decks g h.conserved (by
    intro card hc
    apply InteractionInventory.supported_legacy decks g h.conserved h.legacy g.actor
    simp [InteractionInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat,hc]) action member)

end InteractionCastSelection
