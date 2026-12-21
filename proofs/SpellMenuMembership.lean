import SpellLegalMenu

open Aeneas Aeneas.Std mtg_engine
namespace SpellMenuMembership
open InteractionActivation

theorem hand (cards : List cards.Card) (pool : interaction.ManaPool) (timing : Bool)
    (targets : List Target) (hb : cards.length ≤ 40) (hc : ∀ c ∈ cards, c.val < 46)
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

/-- Filtering can only remove raw menu entries. This bridge retains the old
    classification used by transition proofs without claiming that every raw
    target choice remains legal for a typed program. -/
theorem member (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (action : Action)
    (h : action ∈ SpellLegalMenu.menu g) : InteractionMainMenu.Member g action := by
  unfold SpellLegalMenu.menu at h
  split at h
  · simp only [SpellGameMenu.priority,List.mem_append,List.mem_filter] at h
    rcases h with ⟨mana | spell,_⟩ | control
    · exact Or.inr (Or.inr (Or.inl (by simpa only [InteractionInventory.actor_seat] using mana)))
    · exact Or.inr (Or.inl ((casts decks g inventory action).mp spell))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      exact Or.inr (Or.inr (Or.inr control))
  · simp only [SpellMainMenu.menu,List.mem_append,List.mem_filter] at h
    rcases h with (⟨lands | spell,_⟩ | mana) | control
    · split at lands
      · exact Or.inl ⟨by assumption,lands⟩
      · simp at lands
    · exact Or.inr (Or.inl ((casts decks g inventory action).mp spell))
    · exact Or.inr (Or.inr (Or.inl mana))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      exact Or.inr (Or.inr (Or.inr control))

/-- Complete main-phase membership retains the executable target filter. -/
theorem main (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hh : (seat g).hand.length ≤ 40)
    (hc : ∀ c ∈ (seat g).hand.val, c.val < 46) (action : Action) :
    action ∈ SpellMainMenu.menu g ↔
      InteractionMainMenu.Member g action ∧ SpellActionFilter.legal g action = true := by
  have casts : action ∈ InteractionGameOrder.casts g ↔
      InteractionHandCastMenu.HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
        (InteractionTargetPool.targets g) (seat g).hand.length action :=
    hand _ _ _ _ hh hc (InteractionTargetPool.targets_bound g hb) action
  have manaLegal : action ∈ InteractionManaMenu.menu (pool g)
      (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val →
      SpellActionFilter.legal g action = true := by
    intro member
    simp only [InteractionManaMenu.menu,List.mem_flatMap] at member
    obtain ⟨p,_,member⟩ := member
    split at member
    · simp only [List.mem_singleton] at member
      subst action
      rfl
    · simp at member
  simp only [SpellMainMenu.menu,List.mem_append,List.mem_filter]
  constructor
  · rintro ((⟨lands | spell,allowed⟩ | mana) | control)
    · refine ⟨Or.inl ?_,allowed⟩
      split at lands
      · exact ⟨by assumption,lands⟩
      · simp at lands
    · exact ⟨Or.inr (Or.inl (casts.mp spell)),allowed⟩
    · exact ⟨Or.inr (Or.inr (Or.inl mana)),manaLegal mana⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      refine ⟨Or.inr (Or.inr (Or.inr control)),?_⟩
      rcases control with rfl | rfl <;> rfl
  · rintro ⟨raw,allowed⟩
    rcases raw with ⟨timing,lands⟩ | spell | mana | control
    · exact Or.inl (Or.inl ⟨Or.inl (by simpa [timing] using lands),allowed⟩)
    · exact Or.inl (Or.inl ⟨Or.inr (casts.mpr spell),allowed⟩)
    · exact Or.inl (Or.inr mana)
    · exact Or.inr (by simpa using control)

#print axioms main

#print axioms member
end SpellMenuMembership
