import SpellMenuMembership
import InteractionMainOrder
import InteractionCastSelection

open Aeneas Aeneas.Std mtg_engine

namespace DeploymentMenus
open OpeningActions InteractionActivation

/-- Main-phase menus retain every explicit payment, target and mana choice in
    their actual deterministic order. Sorcery timing gates land plays. -/
noncomputable abbrev menu := SpellMainMenu.menu

@[step] theorem main_menu (g : Game) (live : g.outcome = none)
    (empty : g.triggers.pending.val = [])
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 52)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 52) :
    Game.legal_actions g ⦃ r => r.val = menu g ⦄ := by
  apply WP.spec_mono (SpellMainMenu.legal_order g live empty phase point hb hc unique ha hac hh hhand)
  exact fun _ h => h.2

/-- The ordered list and the complete semantic membership characterization are
    proved about the same actual runtime result. -/
theorem membership (g : Game) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 52)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 52) :
    ∀ action, action ∈ menu g ↔
      SpellMenuMembership.Member g action ∧ SpellActionFilter.legal g action = true := by
  exact SpellMenuMembership.main g hb hh hhand

theorem index_nat (n : Nat) (hn : n ≤ 40) : (index n).val = n := by
  have h := index_val (Usize.ofNat n (by scalar_tac))
  simpa using congrArg UScalar.val h

theorem play_mem (g : Game) (i : Usize)
    (hh : (seat g).hand.length ≤ 40)
    (members : ∀ action, action ∈ menu g ↔
      SpellMenuMembership.Member g action ∧ SpellActionFilter.legal g action = true) :
    Action.PlayLand i ∈ menu g ↔
      InteractionGameCastMenu.sorcery g = true ∧
      ∃ c, (seat g).hand.val[i.val]? = some c ∧
        InteractionLandMenu.land c = true ∧ g.land_played = false := by
  constructor
  · intro hm
    exact InteractionMainMenu.land_member g i hh (SpellMenuMembership.ordinary g _ ((members _).mp hm).1 (by intros; simp))
  · rintro ⟨timing,card,lookup,land,unused⟩
    apply (members _).mpr
    refine ⟨Or.inl (Or.inl ⟨timing, ?_⟩),rfl⟩
    have hi := (List.getElem?_eq_some_iff.mp lookup).1
    simp only [InteractionLandMenu.menu, List.mem_flatMap, List.mem_range]
    refine ⟨i.val, hi, ?_⟩
    simp [InteractionLandMenu.choice, lookup, land, unused]

theorem cast_mem (g : Game) (i : Usize) (payment : interaction.ManaPool)
    (members : ∀ action, action ∈ menu g ↔
      SpellMenuMembership.Member g action ∧ SpellActionFilter.legal g action = true) :
    Action.CastPaid i payment ∈ menu g ↔
      InteractionHandCastMenu.HandAction (seat g).hand.val (pool g)
        (InteractionGameCastMenu.sorcery g) (InteractionTargetPool.targets g)
        (seat g).hand.length (.CastPaid i payment) := by
  constructor
  · intro hm
    exact InteractionCastSelection.expanded_member_spell g _ trivial ((members _).mp hm).1
  · intro hm
    exact (members _).mpr ⟨Or.inl (Or.inr (Or.inl hm)),rfl⟩

theorem targeted_mem (g : Game) (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (members : ∀ action, action ∈ menu g ↔
      SpellMenuMembership.Member g action ∧ SpellActionFilter.legal g action = true) :
    Action.CastTargeted i payment targets ∈ menu g ↔
      InteractionHandCastMenu.HandAction (seat g).hand.val (pool g)
        (InteractionGameCastMenu.sorcery g) (InteractionTargetPool.targets g)
        (seat g).hand.length (.CastTargeted i payment targets) ∧
      SpellActionFilter.legal g (.CastTargeted i payment targets) = true := by
  constructor
  · intro hm
    exact ⟨InteractionCastSelection.expanded_member_spell g _ trivial ((members _).mp hm).1,((members _).mp hm).2⟩
  · intro hm
    exact (members _).mpr ⟨Or.inl (Or.inr (Or.inl hm.1)),hm.2⟩

end DeploymentMenus
