import SpellLegalMenu

open Aeneas Aeneas.Std mtg_engine
namespace SpellMenuMembership
open InteractionActivation

theorem hand (cards : List cards.Card) (pool : interaction.ManaPool) (timing : Bool)
    (targets : List Target) (hb : cards.length ≤ 40) (hc : ∀ c ∈ cards, c.val < 52)
    (ht : targets.length ≤ 82) (action : Action) :
    action ∈ InteractionHandOrder.menu cards pool timing targets cards.length ↔
      InteractionHandCastMenu.HandAction cards pool timing targets cards.length action := by
  have big : 17423360 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
  let hand := Slice.from cards (by omega)
  let ts := Slice.from targets (by omega)
  let initial := alloc.vec.Vec.new Action
  have order := InteractionHandOrder.hand_order hand pool timing ts initial
    (by simpa [hand] using hb) (by simpa [hand] using hc) (by simpa [ts] using ht)
    (by simpa [initial,alloc.vec.Vec.new] using big)
  have semantics := InteractionHandCastMenu.hand_casts_refines hand pool timing ts initial
    (by simpa [hand] using hb) (by simpa [hand] using hc) (by simpa [ts] using ht)
    (by simpa [initial,alloc.vec.Vec.new] using big)
  obtain ⟨r,he,ho,hs⟩ := InteractionEffects.exact_result _ _ (WP.spec_and order semantics)
  have mem := hs.2 action
  rw [ho.2] at mem
  simpa [hand,ts,initial,alloc.vec.Vec.new] using mem

theorem casts (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (action : Action) :
    action ∈ InteractionGameOrder.casts g ↔
      InteractionHandCastMenu.HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
        (InteractionTargetPool.targets g) (seat g).hand.length action := by
  have count := InteractionInventory.seat_total decks g inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  simp [alloc.vec.Vec.length] at count
  apply hand _ _ _ _ (by omega) _ _ action
  · intro c hc
    apply InteractionInventory.supported decks g inventory g.actor
    simp [InteractionInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat,hc]
  · apply InteractionTargetPool.targets_bound
    intro i
    fin_cases i
    · have h := InteractionInventory.seat_total decks g inventory .One
      simp [TwoDeck.atPlayer,TwoDeck.player] at h
      simp
      omega
    · have h := InteractionInventory.seat_total decks g inventory .Two
      simp [TwoDeck.atPlayer,TwoDeck.player] at h
      simp
      omega

noncomputable def activation (g : Game) (action : Action) : Prop :=
  action ∈ (seat g).board.val.flatMap
    (ActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g))

noncomputable def Member (g : Game) (action : Action) : Prop :=
  InteractionMainMenu.Member g action ∨ activation g action

theorem activation_shape (g : Game) (action : Action) (member : activation g action) :
    ∃ id payment targets, action = .Activate id payment targets := by
  simp only [activation,List.mem_flatMap] at member
  obtain ⟨p,_,here⟩ := member
  unfold ActivatedOuter.sourceActions at here
  cases definition : (Mana.facts p.card).ability <;> try simp [definition] at here
  case Activated ability =>
    simp only [definition,ActivatedPerSource.menu,List.mem_flatMap] at here
    obtain ⟨payment,_,here⟩ := here
    cases effect : ability.effect
    · simp only [ActivatedPerSource.perPayment,effect] at here
      split at here
      · simp only [List.mem_singleton] at here
        exact ⟨_,_,_,here⟩
      · simp at here
    · simp only [ActivatedPerSource.perPayment,effect,ActivatedPayments.programActions] at here
      split at here
      · simp only [ActivatedMenu.choices,List.mem_map] at here
        obtain ⟨targets,_,eq⟩ := here
        exact ⟨_,_,_,eq.symm⟩
      · simp at here

theorem activation_legal (g : Game) (action : Action) (member : activation g action) :
    SpellActionFilter.legal g action = true := by
  obtain ⟨id,payment,targets,rfl⟩ := activation_shape g action member
  rfl

theorem ordinary (g : Game) (action : Action) (member : Member g action)
    (notActivated : ∀ id payment targets, action ≠ .Activate id payment targets) :
    InteractionMainMenu.Member g action := by
  rcases member with old | activation
  · exact old
  · obtain ⟨id,payment,targets,eq⟩ := activation_shape g action activation
    exact False.elim (notActivated id payment targets eq)

/-- The expanded classification includes activated definitions explicitly. -/
theorem member (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (action : Action)
    (h : action ∈ SpellLegalMenu.menu g) : Member g action := by
  unfold SpellLegalMenu.menu at h
  split at h
  · simp only [SpellGameMenu.priority,List.mem_append,List.mem_filter] at h
    rcases h with (⟨mana | spell,_⟩ | activated) | control
    · exact Or.inl (Or.inr (Or.inr (Or.inl (by simpa only [InteractionInventory.actor_seat] using mana))))
    · exact Or.inl (Or.inr (Or.inl ((casts decks g inventory action).mp spell)))
    · exact Or.inr activated
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      exact Or.inl (Or.inr (Or.inr (Or.inr control)))
  · simp only [SpellMainMenu.menu,List.mem_append,List.mem_filter] at h
    rcases h with ((⟨lands | spell,_⟩ | activated) | mana) | control
    · apply Or.inl; apply Or.inl
      split at lands
      · exact ⟨by assumption,lands⟩
      · simp at lands
    · exact Or.inl (Or.inr (Or.inl ((casts decks g inventory action).mp spell)))
    · exact Or.inr activated
    · exact Or.inl (Or.inr (Or.inr (Or.inl mana)))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      exact Or.inl (Or.inr (Or.inr (Or.inr control)))

/-- Complete main-phase membership retains the executable target filter. -/
theorem main (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hh : (seat g).hand.length ≤ 40)
    (hc : ∀ c ∈ (seat g).hand.val, c.val < 52) (action : Action) :
    action ∈ SpellMainMenu.menu g ↔ Member g action ∧ SpellActionFilter.legal g action = true := by
  have casts : action ∈ InteractionGameOrder.casts g ↔
      InteractionHandCastMenu.HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
        (InteractionTargetPool.targets g) (seat g).hand.length action :=
    hand _ _ _ _ hh hc (InteractionTargetPool.targets_bound g hb) action
  have manaLegal : action ∈ InteractionManaMenu.menu (pool g)
      (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val → SpellActionFilter.legal g action = true := by
    intro member
    simp only [InteractionManaMenu.menu,List.mem_flatMap] at member
    obtain ⟨p,_,member⟩ := member
    split at member
    · simp only [List.mem_singleton] at member
      subst action; rfl
    · simp at member
  simp only [SpellMainMenu.menu,List.mem_append,List.mem_filter]
  constructor
  · rintro (((⟨lands | spell,allowed⟩ | activated) | mana) | control)
    · refine ⟨Or.inl (Or.inl ?_),allowed⟩
      split at lands
      · exact ⟨by assumption,lands⟩
      · simp at lands
    · exact ⟨Or.inl (Or.inr (Or.inl (casts.mp spell))),allowed⟩
    · exact ⟨Or.inr activated,activation_legal g action activated⟩
    · exact ⟨Or.inl (Or.inr (Or.inr (Or.inl mana))),manaLegal mana⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      refine ⟨Or.inl (Or.inr (Or.inr (Or.inr control))),?_⟩
      rcases control with rfl | rfl <;> rfl
  · rintro ⟨raw,allowed⟩
    rcases raw with raw | activated
    · rcases raw with ⟨timing,lands⟩ | spell | mana | control
      · exact Or.inl (Or.inl (Or.inl ⟨Or.inl (by simpa [timing] using lands),allowed⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨Or.inr (casts.mpr spell),allowed⟩))
      · exact Or.inl (Or.inr mana)
      · exact Or.inr (by simpa using control)
    · exact Or.inl (Or.inl (Or.inr activated))

#print axioms main
#print axioms member
end SpellMenuMembership
