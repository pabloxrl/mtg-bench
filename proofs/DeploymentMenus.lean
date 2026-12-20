import InteractionMainOrder
import InteractionCastSelection

open Aeneas Aeneas.Std mtg_engine

namespace DeploymentMenus
open OpeningActions InteractionActivation

/-- Main-phase menus retain every explicit payment, target and mana choice in
    their actual deterministic order. Sorcery timing gates land plays. -/
noncomputable abbrev menu := InteractionMainOrder.menu

@[step] theorem main_menu (g : Game) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 34)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 37) :
    Game.legal_actions g ⦃ r => r.val = menu g ⦄ := by
  apply WP.spec_mono (InteractionMainOrder.legal_order g live phase point hb hc ha hac hh hhand)
  exact fun _ h => h.2

/-- The ordered list and the complete semantic membership characterization are
    proved about the same actual runtime result. -/
theorem membership (g : Game) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 34)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 37) :
    ∀ action, action ∈ menu g ↔ InteractionMainMenu.Member g action := by
  obtain ⟨actions, order, bound, members⟩ := WP.spec_exists
    (WP.spec_and (main_menu g live phase point hb hc ha hac hh hhand)
      (InteractionMainMenu.legal g live phase point hb hc ha hac hh hhand))
  simpa only [order] using members

theorem index_nat (n : Nat) (hn : n ≤ 40) : (index n).val = n := by
  have h := index_val (Usize.ofNat n (by scalar_tac))
  simpa using congrArg UScalar.val h

theorem play_mem (g : Game) (i : Usize)
    (hh : (seat g).hand.length ≤ 40)
    (members : ∀ action, action ∈ menu g ↔ InteractionMainMenu.Member g action) :
    Action.PlayLand i ∈ menu g ↔
      InteractionGameCastMenu.sorcery g = true ∧
      ∃ c, (seat g).hand.val[i.val]? = some c ∧
        InteractionLandMenu.land c = true ∧ g.land_played = false := by
  constructor
  · intro hm
    exact InteractionMainMenu.land_member g i hh ((members _).mp hm)
  · rintro ⟨timing,card,lookup,land,unused⟩
    apply (members _).mpr
    apply Or.inl
    refine ⟨timing, ?_⟩
    have hi := (List.getElem?_eq_some_iff.mp lookup).1
    simp only [InteractionLandMenu.menu, List.mem_flatMap, List.mem_range]
    refine ⟨i.val, hi, ?_⟩
    simp [InteractionLandMenu.choice, lookup, land, unused]

theorem cast_mem (g : Game) (i : Usize) (payment : interaction.ManaPool)
    (members : ∀ action, action ∈ menu g ↔ InteractionMainMenu.Member g action) :
    Action.CastPaid i payment ∈ menu g ↔
      InteractionHandCastMenu.HandAction (seat g).hand.val (pool g)
        (InteractionGameCastMenu.sorcery g) (InteractionTargetPool.targets g)
        (seat g).hand.length (.CastPaid i payment) := by
  constructor
  · intro hm
    exact InteractionCastSelection.member_spell g _ trivial ((members _).mp hm)
  · intro hm
    exact (members _).mpr (Or.inr (Or.inl hm))

theorem targeted_mem (g : Game) (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (members : ∀ action, action ∈ menu g ↔ InteractionMainMenu.Member g action) :
    Action.CastTargeted i payment targets ∈ menu g ↔
      InteractionHandCastMenu.HandAction (seat g).hand.val (pool g)
        (InteractionGameCastMenu.sorcery g) (InteractionTargetPool.targets g)
        (seat g).hand.length (.CastTargeted i payment targets) := by
  constructor
  · intro hm
    exact InteractionCastSelection.member_spell g _ trivial ((members _).mp hm)
  · intro hm
    exact (members _).mpr (Or.inr (Or.inl hm))

end DeploymentMenus
