import SharedLegalMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedMenuMembership
open InteractionActivation

theorem hand (cards : List cards.Card) (pool : interaction.ManaPool) (timing : Bool)
    (targets : List Target) (hb : cards.length ≤ 40) (hc : ∀ c ∈ cards, c.val < 60)
    (ht : targets.length ≤ 482) (action : Action) :
    action ∈ SharedHandOrder.menu cards pool timing targets cards.length ↔
      SharedHandCastMenu.HandAction cards pool timing targets cards.length action := by
  have big : 595983360 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
  let hand := Slice.from cards (by omega)
  let ts := Slice.from targets (by omega)
  let initial := alloc.vec.Vec.new Action
  have order := SharedHandOrder.hand_order hand pool timing ts initial
    (by simpa [hand] using hb) (by simpa [hand] using hc) (by simpa [ts] using ht)
    (by simpa [initial,alloc.vec.Vec.new] using big)
  have semantics := SharedHandCastMenu.hand_casts_refines hand pool timing ts initial
    (by simpa [hand] using hb) (by simpa [hand] using hc) (by simpa [ts] using ht)
    (by simpa [initial,alloc.vec.Vec.new] using big)
  obtain ⟨r,he,ho,hs⟩ := InteractionEffects.exact_result _ _ (WP.spec_and order semantics)
  have mem := hs.2 action
  rw [ho.2] at mem
  simpa [hand,ts,initial,alloc.vec.Vec.new] using mem

theorem casts (decks : Player → cards.Deck) (g : Game)
    (core : SharedCore.Core decks g) (action : Action) :
    action ∈ SharedGameMenu.casts g ↔
      SharedHandCastMenu.HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
        (InteractionTargetPool.targets g) (seat g).hand.length action := by
  have count := SharedInventory.total decks g core.inventory g.actor
  simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,
    InteractionInventory.actor_seat] at count
  apply hand _ _ _ _ (by change (seat g).hand.val.length ≤ 40; omega) ?_
    (SharedTargetPool.targets_bound g (SharedObjectBounds.boards g core.resources.1 core.resources.2.1)) action
  intro c member
  apply SharedInventory.supported decks g core.inventory g.actor c
  simp [SharedInventory.inventory,SpellDestroy.seatInventory,InteractionInventory.actor_seat,member]

theorem land_menu_same : SharedLandMenu.menu = InteractionLandMenu.menu := by
  rfl

noncomputable def activation (g : Game) (action : Action) : Prop :=
  action ∈ (seat g).board.val.flatMap
    (SharedActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g))

noncomputable def Member (g : Game) (action : Action) : Prop :=
  InteractionMainMenu.Member g action ∨ activation g action

theorem activation_shape (g : Game) (action : Action) (member : activation g action) :
    ∃ id payment targets, action = .Activate id payment targets := by
  simp only [activation,List.mem_flatMap] at member
  obtain ⟨p,_,here⟩ := member
  unfold SharedActivatedOuter.sourceActions at here
  split at here <;> try simp at here
  cases definition : (Mana.facts p.card).ability <;> try simp [definition] at here
  case Activated ability =>
    simp only [definition,SharedActivatedPerSource.menu,List.mem_flatMap] at here
    obtain ⟨payment,_,here⟩ := here
    cases effect : ability.effect
    · simp only [SharedActivatedPerSource.perPayment,effect] at here
      split at here
      · simp only [List.mem_singleton] at here
        exact ⟨_,_,_,here⟩
      · simp at here
    · simp only [SharedActivatedPerSource.perPayment,effect,SharedActivatedPayments.programActions] at here
      split at here
      · simp only [ActivatedMenu.choices,List.mem_map] at here
        obtain ⟨targets,_,eq⟩ := here
        exact ⟨_,_,_,eq.symm⟩
      · simp at here

theorem activation_legal (g : Game) (action : Action) (member : activation g action) :
    SharedActionFilter.legal g action = true := by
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
    (core : SharedCore.Core decks g) (action : Action)
    (h : action ∈ SharedLegalMenu.menu g) : Member g action := by
  unfold SharedLegalMenu.menu at h
  split at h
  · simp only [SharedGameMenu.priority,List.mem_append,List.mem_filter] at h
    rcases h with (⟨mana | spell,_⟩ | activated) | control
    · exact Or.inl (Or.inr (Or.inr (Or.inl (by simpa only [InteractionInventory.actor_seat] using mana))))
    · exact Or.inl (Or.inr (Or.inl ((casts decks g core action).mp spell)))
    · exact Or.inr activated
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      exact Or.inl (Or.inr (Or.inr (Or.inr control)))
  · simp only [SharedMainMenu.menu,List.mem_append,List.mem_filter] at h
    rcases h with ((⟨lands | spell,_⟩ | activated) | mana) | control
    · apply Or.inl; apply Or.inl
      split at lands
      · exact ⟨by assumption,lands⟩
      · simp at lands
    · exact Or.inl (Or.inr (Or.inl ((casts decks g core action).mp spell)))
    · exact Or.inr activated
    · exact Or.inl (Or.inr (Or.inr (Or.inl mana)))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at control
      exact Or.inl (Or.inr (Or.inr (Or.inr control)))

/-- Complete main-phase membership retains the executable target filter. -/
theorem main (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (hh : (seat g).hand.length ≤ 40)
    (hc : ∀ c ∈ (seat g).hand.val, c.val < 60) (action : Action) :
    action ∈ SharedMainMenu.menu g ↔ Member g action ∧ SharedActionFilter.legal g action = true := by
  have casts : action ∈ SharedGameMenu.casts g ↔
      SharedHandCastMenu.HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
        (InteractionTargetPool.targets g) (seat g).hand.length action :=
    hand _ _ _ _ hh hc (SharedTargetPool.targets_bound g hb) action
  have manaLegal : action ∈ InteractionManaMenu.menu (pool g)
      (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val → SharedActionFilter.legal g action = true := by
    intro member
    simp only [InteractionManaMenu.menu,List.mem_flatMap] at member
    obtain ⟨p,_,member⟩ := member
    split at member
    · simp only [List.mem_singleton] at member
      subst action; rfl
    · simp at member
  simp only [SharedMainMenu.menu,List.mem_append,List.mem_filter]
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
      · exact Or.inl (Or.inl (Or.inl ⟨Or.inl (by rw [if_pos timing,land_menu_same]; exact lands),allowed⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨Or.inr (casts.mpr spell),allowed⟩))
      · exact Or.inl (Or.inr mana)
      · exact Or.inr (by simpa using control)
    · exact Or.inl (Or.inl (Or.inr activated))

#print axioms main
#print axioms member
end SharedMenuMembership
