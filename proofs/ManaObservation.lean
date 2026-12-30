import ManaHistory

-- Automatic source selection below is the extracted legacy replay adapter.
-- Runtime pool-payment refinement is in InteractionMana; new casting composition remains separate.

open Aeneas Aeneas.Std mtg_engine
namespace ManaObservation
open ManaGame Mana Deployment

/-- Erase only which interchangeable basic land was tapped. Creature taps,
IDs, card identities, sickness, damage and board order remain observable. The
separate ready count retains the budget; this does not erase wasted resources. -/
def permanent (p : Permanent) : Permanent :=
  if land p then {p with tapped := false} else p

def board (ps : List Permanent) : List Permanent := ps.map permanent

@[simp] theorem card (p : Permanent) : (permanent p).card = p.card := by
  unfold permanent; split <;> rfl

@[simp] theorem id (p : Permanent) : (permanent p).id = p.id := by
  unfold permanent; split <;> rfl

@[simp] theorem temporary (p : Permanent) : (permanent p).temporary = p.temporary := by
  unfold permanent; split <;> rfl

@[simp] theorem token (p : Permanent) : (permanent p).token = p.token := by
  unfold permanent; split <;> rfl

@[simp] theorem counters (p : Permanent) : (permanent p).plus_one_counters = p.plus_one_counters := by
  unfold permanent; split <;> rfl

@[simp] theorem combat_power (p : Permanent) :
    TwoDeck.combatPower (TwoDeck.permanent (permanent p)) =
      TwoDeck.combatPower (TwoDeck.permanent p) := by
  simp [TwoDeck.combatPower,TwoDeck.permanent]
  rfl

/-- Tapping only eligible basic lands preserves every erased board field. -/
theorem tapped_board (ps : List Permanent) (ids : List Nat)
    (hs : ∀ i ∈ ids, i < ps.length ∧ availableAt ps i = true) :
    board (tapped ps ids) = board ps := by
  apply List.ext_getElem
  · simp [board]
  · intro i h1 h2
    have hi : i < ps.length := by simpa [board] using h2
    simp only [board,List.getElem_map,tapped_get ps ids i hi]
    split
    · rename_i hm
      have hav := (hs i hm).2
      simp only [availableAt,List.getElem?_eq_getElem hi,Option.any_some] at hav
      have hl : land ps[i] = true := (Bool.and_eq_true_iff.mp hav).1
      have hl' : land {ps[i] with tapped := true} = true := hl
      simp only [permanent,hl,hl',↓reduceIte]
    · rfl

/-- Equal-cost legal payments agree on the complete erased board and on the
remaining budget; equality of raw tapped-land observations is not asserted. -/
theorem choices {ps : List Permanent} {a b : List Nat}
    (ha : a.Nodup) (hb : b.Nodup) (hlen : a.length = b.length)
    (hsa : ∀ i ∈ a, i < ps.length ∧ availableAt ps i = true)
    (hsb : ∀ i ∈ b, i < ps.length ∧ availableAt ps i = true) :
    board (tapped ps a) = board (tapped ps b) ∧
      ready (tapped ps a) = ready (tapped ps b) := by
  rw [tapped_board ps a hsa,tapped_board ps b hsb,
    ready_tapped ps a ha hsa,ready_tapped ps b hb hsb,hlen]
  exact ⟨rfl,rfl⟩

@[simp] theorem attack_eligible (cs : List Combat) (p : Permanent) : CombatMenus.eligible cs (permanent p) = CombatMenus.eligible cs p := by
  by_cases hl : land p = true
  · have physical : p.token = none := (by simpa [land,or_assoc] using hl : p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)).1
    have hc : p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37 := (by simpa [land,or_assoc] using hl : p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)).2
    rcases hc with hc | hc | hc | hc <;> simp [permanent,hl,CombatMenus.eligible,hc,physical]
  · simp [permanent,hl]

@[simp] theorem block_choices (ab : List Permanent) (cs : List Combat) (p : Permanent) :
    CombatMenus.blockChoices ab cs (permanent p) = CombatMenus.blockChoices ab cs p := by
  by_cases hl : land p = true
  · have physical : p.token = none := (by simpa [land,or_assoc] using hl : p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)).1
    have hc : p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37 := (by simpa [land,or_assoc] using hl : p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)).2
    simp [permanent,hl,CombatMenus.blockChoices,hc,physical]
  · simp [permanent,hl]

/-- Every attack and block menu survives the projection, including ordered IDs.
This is stronger than preserving only future creature affordability. -/
theorem combat_menus (ps : List Permanent) (ab : List Permanent) (cs : List Combat) :
    CombatMenus.attacks cs (board ps) = CombatMenus.attacks cs ps ∧
      CombatMenus.blocks ab cs (board ps) = CombatMenus.blocks ab cs ps := by
  constructor
  · induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [board,List.map_cons,CombatMenus.attacks,List.filter_cons] at *
      rw [attack_eligible]
      split <;> simpa using ih
  · simp only [CombatMenus.blocks,board,List.flatMap_map]
    congr 1
    funext p
    exact block_choices ab cs p

@[simp] theorem allowed_board (ps : List Permanent) (card : Permanent) (id : U8) :
    FlyingLegality.allowed (board ps) card id = FlyingLegality.allowed ps card id := by
  simp only [FlyingLegality.allowed, board, List.any_map]
  congr 1
  funext p
  simp [Function.comp_def, permanent]
  split <;> rfl

theorem blocks_attackers {a b : List Permanent} (he : board a = board b)
    (cs : List Combat) (ps : List Permanent) :
    CombatMenus.blocks a cs ps = CombatMenus.blocks b cs ps := by
  have allowed : ∀ card id, FlyingLegality.allowed a card id = FlyingLegality.allowed b card id := by
    intro card id
    rw [← allowed_board a, ← allowed_board b, he]
  unfold CombatMenus.blocks
  congr 1
  funext p
  simp only [CombatMenus.blockChoices, CombatMenus.targets, allowed]

def Equivalent (a b : List Permanent) : Prop := board a = board b ∧ ready a = ready b

theorem menus {a b} (h : Equivalent a b) (ab : List Permanent) (cs : List Combat) :
    CombatMenus.attacks cs a = CombatMenus.attacks cs b ∧ CombatMenus.blocks ab cs a = CombatMenus.blocks ab cs b := by
  have ha := combat_menus a ab cs
  have hb := combat_menus b ab cs
  rw [← ha.1,← hb.1,← ha.2,← hb.2,h.1]
  exact ⟨rfl,rfl⟩

@[simp] theorem damage (p : Permanent) : (permanent p).damage = p.damage := by
  unfold permanent; split <;> rfl

@[simp] theorem dead (dt : Array Bool 240#usize) (p : Permanent) : AdvancedDeaths.dead dt (permanent p) = AdvancedDeaths.dead dt p := by
  simp only [AdvancedDeaths.dead,PermanentToughness.effective,PermanentToughness.printed,card,damage,id,temporary,token,counters]
  rfl

@[simp] theorem land_flag (p : Permanent) : land (permanent p) = land p := by
  simp only [land,card,token]

theorem land_count (ps : List Permanent) : lands (board ps) = lands ps := by
  apply lands_flags
  simp only [board,List.map_map,Function.comp_def,land_flag]

theorem same_lands {a b} (h : Equivalent a b) : lands a = lands b := by
  rw [← land_count a,← land_count b,h.1]

def power (ps : List Permanent) (target : U8) : Nat :=
  ((ps.find? (fun p => p.id == target)).map (fun p => TwoDeck.combatPower (TwoDeck.permanent p))).getD 0

theorem power_board (ps : List Permanent) (target : U8) : power (board ps) target = power ps target := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [board,List.map_cons,power,List.find?_cons,id] at *
    split <;> simp_all only [Option.map_some,Option.getD_some,combat_power]

theorem power_equal {a b} (h : Equivalent a b) (target : U8) : power a target = power b target := by
  rw [← power_board a,← power_board b,h.1]

theorem survivors_board (ps : List Permanent) (dt : Array Bool 240#usize) :
    board (AdvancedDeaths.survivors dt ps) = AdvancedDeaths.survivors dt (board ps) := by
  simp only [board,AdvancedDeaths.survivors,List.filter_map,Function.comp_def,dead]

theorem deaths_board (ps : List Permanent) (dt : Array Bool 240#usize) : AdvancedDeaths.deaths dt (board ps) = AdvancedDeaths.deaths dt ps := by
  simp only [AdvancedDeaths.deaths,board,List.filter_map,Function.comp_def,dead,List.map_map,card,token]

theorem survivors_equal {a b} (h : Equivalent a b) (dt : Array Bool 240#usize) :
    Equivalent (AdvancedDeaths.survivors dt a) (AdvancedDeaths.survivors dt b) ∧
      AdvancedDeaths.deaths dt a = AdvancedDeaths.deaths dt b := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [survivors_board,survivors_board,h.1]
  · rw [ready_survivors,ready_survivors,h.2]
  · rw [← deaths_board a dt,← deaths_board b dt,h.1]

theorem clear_permanent (p : Permanent) :
    permanent (TurnSeats.cleared p) = TurnSeats.cleared (permanent p) := by
  unfold permanent
  have he : land (TurnSeats.cleared p) = land p := rfl
  rw [he]
  split <;> rfl

theorem untap_permanent (p : Permanent) :
    permanent (TurnSeats.ready p) = TurnSeats.ready (permanent p) := by
  unfold permanent
  have he : land (TurnSeats.ready p) = land p := rfl
  rw [he]
  split <;> rfl

theorem cleared_equal {a b} (h : Equivalent a b) :
    Equivalent (a.map TurnSeats.cleared) (b.map TurnSeats.cleared) := by
  constructor
  · have he := congrArg (List.map TurnSeats.cleared) h.1
    simp only [board,List.map_map,Function.comp_def,clear_permanent]
    simpa only [board,List.map_map,Function.comp_def] using he
  · rw [ready_cleared,ready_cleared,h.2]

theorem untapped_equal {a b} (h : Equivalent a b) :
    Equivalent (a.map TurnSeats.ready) (b.map TurnSeats.ready) := by
  constructor
  · have he := congrArg (List.map TurnSeats.ready) h.1
    simp only [board,List.map_map,Function.comp_def,untap_permanent]
    simpa only [board,List.map_map,Function.comp_def] using he
  · rw [ready_untapped,ready_untapped]
    exact same_lands h

theorem monocolor_board (ps : List Permanent) (color : cards.Color) :
    ManaChoices.Monocolor (board ps) color ↔ ManaChoices.Monocolor ps color := by
  constructor
  · intro hm p hp hl
    have hh := hm (permanent p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    simpa only [card] using hh (by simpa only [card] using hl)
  · intro hm p hp hl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa only [card] using hm q hq (by simpa only [card] using hl)

theorem monocolor_transport {a b} (h : Equivalent a b) (color : cards.Color)
    (ha : ManaChoices.Monocolor a color) : ManaChoices.Monocolor b color := by
  apply (monocolor_board b color).mp
  rw [← h.1]
  exact (monocolor_board a color).mpr ha

theorem payable_budget (ps : List Permanent) (c : cards.Card)
    (hm : ManaChoices.Monocolor ps (facts c).color) :
    Payable ps c ↔ ManaTrace.cost c ≤ ready ps := by
  have he := funext (ManaChoices.matching_mono ps (facts c).color hm)
  unfold Payable
  rw [he,ready_scanned]
  unfold ManaTrace.cost
  omega

theorem payable_equal {a b} (h : Equivalent a b) (c : cards.Card)
    (ha : ManaChoices.Monocolor a (facts c).color)
    (hb : ManaChoices.Monocolor b (facts c).color) : Payable a c ↔ Payable b c := by
  rw [payable_budget a c ha,payable_budget b c hb,h.2]

/-- The projection is preserved by the board operations relevant after payment.
This remains a local relation; full game-step simulation remains a separate obligation. -/
def Stable (a b : List Permanent) : Prop :=
  Equivalent a b ∧
  (∀ ab cs, CombatMenus.attacks cs a = CombatMenus.attacks cs b ∧ CombatMenus.blocks ab cs a = CombatMenus.blocks ab cs b) ∧
  (∀ target, power a target = power b target) ∧
  Equivalent (a.map TurnSeats.cleared) (b.map TurnSeats.cleared) ∧
  Equivalent (a.map TurnSeats.ready) (b.map TurnSeats.ready) ∧
  (∀ dt, Equivalent (AdvancedDeaths.survivors dt a) (AdvancedDeaths.survivors dt b)) ∧
  (∀ dt, AdvancedDeaths.deaths dt a = AdvancedDeaths.deaths dt b) ∧
  ∀ c, ManaChoices.Monocolor a (facts c).color → ManaChoices.Monocolor b (facts c).color →
    (Payable a c ↔ Payable b c)

theorem stable {a b} (h : Equivalent a b) : Stable a b :=
  ⟨h,menus h,power_equal h,cleared_equal h,untapped_equal h,
    (fun dt => (survivors_equal h dt).1),(fun dt => (survivors_equal h dt).2),payable_equal h⟩

def Payment (g : Game) (c : cards.Card) (result : Option (alloc.vec.Vec Usize)) : Prop :=
  let ps := (TurnCleanup.seatAt g g.active).board.val
  ∀ selected, result = some selected → ∀ explicit : List Nat,
    explicit.Nodup → explicit.length = ManaTrace.cost c →
    (∀ i ∈ explicit, i < ps.length ∧ availableAt ps i = true) →
    Stable (tapped ps (selected.val.map UScalar.val)) (tapped ps explicit)

/-- Actual selected payments preserve all projected permanent fields and all
combat choices compared with any explicit eligible equal-cost payment. -/
theorem payment {decks g} (h : ActivatedInvariant.Domain decks g)
    (hp : g.phase = .Main1 ∨ g.phase = .Main2) (ho : g.outcome = none)
    (c : cards.Card) (hc : c ∈ (DeploymentAPI.seat g).hand.val) :
    Game.legacy_payment g c ⦃ result => Payment g c result ⦄ := by
  have card : c.val < 52 := by
    apply ActivatedInventory.supported_legacy decks g h.structural.inventory h.structural.legacy g.actor c
    simp only [ActivatedInventory.inventory,InteractionInventory.seatCards,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (by simpa only [DeploymentAPI.seat_at] using hc))))
  have boards : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40 := by
    have total := ActivatedInventory.seat_total decks g h.structural.inventory g.active
    omega
  have cards : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val, p.card.val < 52 := by
    intro p member
    apply ActivatedInventory.supported_legacy decks g h.structural.inventory h.structural.legacy g.active p.card
    simp only [ActivatedInventory.inventory,InteractionInventory.seatCards,List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨p,member,rfl⟩))
  apply WP.spec_mono (Mana.payment_checked g c card boards cards)
  rintro result ⟨_,_,hs⟩ selected hsel explicit hn hlen hel
  have hs := hs selected hsel
  have he : Equivalent (tapped (TurnCleanup.seatAt g g.active).board.val (selected.val.map UScalar.val))
      (tapped (TurnCleanup.seatAt g g.active).board.val explicit) := by
    apply choices hs.1 hn
    · simpa only [List.length_map] using hs.2.1.trans hlen.symm
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact hs.2.2.1 j hj
    · exact hel
  exact stable he

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ c, c ∈ (DeploymentAPI.seat g).hand.val →
        (g.phase = .Main1 ∨ g.phase = .Main2) → g.outcome = none →
        Game.legacy_payment g c ⦃ result => Payment g c result ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy xs)
  rintro g ⟨initial,hi,history,h⟩ c hc hp ho
  exact payment (h ho).state.live.combat.turn.state.core hp ho c hc

end ManaObservation
