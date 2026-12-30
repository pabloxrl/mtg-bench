import ManaChoices
import Composition
import ActivatedCoreHistory

-- Automatic source selection below is the extracted legacy replay adapter.
-- Runtime pool-payment refinement is in InteractionMana; new casting composition remains separate.

open Aeneas Aeneas.Std mtg_engine

namespace ManaTrace
noncomputable section

/-- Observable resource events. Land identities, taps and floating mana are
hidden by this projection; this is not equality of public Game observations. -/
inductive Event where
  | spend (cost : Nat)
  | boundary
  | land
  | untap
  deriving DecidableEq

/-- Only basic lands produce mana in the supported pool. A resource state tracks
all lands, untapped lands and the floating pool of their single color. -/
structure Resources where
  lands : Nat
  ready : Nat
  floating : Nat
  deriving DecidableEq

/-- Expanded resource semantics: activate one land, spend floating mana, expire
unused mana, play an untapped land, or untap at the next turn. -/
inductive Expanded : Resources → List Event → Resources → Prop where
  | nil (s) : Expanded s [] s
  | tap {l r f es t} : Expanded ⟨l,r,f+1⟩ es t →
      Expanded ⟨l,r+1,f⟩ es t
  | spend {l r f n es t} : n ≤ f → Expanded ⟨l,r,f-n⟩ es t →
      Expanded ⟨l,r,f⟩ (.spend n :: es) t
  | boundary {l r f es t} : Expanded ⟨l,r,0⟩ es t →
      Expanded ⟨l,r,f⟩ (.boundary :: es) t
  | land {l r f es t} : Expanded ⟨l+1,r+1,f⟩ es t →
      Expanded ⟨l,r,f⟩ (.land :: es) t
  | untap {l r f es t} : Expanded ⟨l,l,0⟩ es t →
      Expanded ⟨l,r,f⟩ (.untap :: es) t

/-- Collapsed payment uses the untapped resource budget at casting time.
Boundary does not consume any budget because no unused mana was activated. -/
inductive Collapsed : Nat → Nat → List Event → Nat → Nat → Prop where
  | nil (l r) : Collapsed l r [] l r
  | spend {l r n es lt rt} : n ≤ r → Collapsed l (r-n) es lt rt →
      Collapsed l r (.spend n :: es) lt rt
  | boundary {l r es lt rt} : Collapsed l r es lt rt →
      Collapsed l r (.boundary :: es) lt rt
  | land {l r es lt rt} : Collapsed (l+1) (r+1) es lt rt →
      Collapsed l r (.land :: es) lt rt
  | untap {l r es lt rt} : Collapsed l l es lt rt →
      Collapsed l r (.untap :: es) lt rt

/-- Expanded traces, including deliberate waste at arbitrary boundaries, remain
expressible after erasing taps. The collapsed state can have more resources;
claiming equality here would incorrectly hide the effect of wasting mana. -/
theorem erase {s es t} (h : Expanded s es t) :
    ∀ r, s.ready + s.floating ≤ r →
      ∃ rt, Collapsed s.lands r es t.lands rt ∧ t.ready + t.floating ≤ rt := by
  induction h with
  | nil s => intro r hr; exact ⟨r,.nil _ _,hr⟩
  | tap h ih => intro r hr; exact ih r (by dsimp at *; omega)
  | @spend l ready floating n es t hn h ih =>
      intro r hr
      obtain ⟨rt,ht,hbound⟩ := ih (r-n) (by dsimp at *; omega)
      exact ⟨rt,.spend (by dsimp at *; omega) ht,hbound⟩
  | boundary h ih =>
      intro r hr
      obtain ⟨rt,ht,hbound⟩ := ih r (by dsimp at *; omega)
      exact ⟨rt,.boundary ht,hbound⟩
  | land h ih =>
      intro r hr
      obtain ⟨rt,ht,hbound⟩ := ih (r+1) (by dsimp at *; omega)
      exact ⟨rt,.land ht,hbound⟩
  | @untap l ready floating es t h ih =>
      intro r hr
      obtain ⟨rt,ht,hbound⟩ := ih l (by simp)
      exact ⟨rt,.untap ht,hbound⟩

/-- A finite batch of activations is realizable one basic land at a time. -/
theorem activate (l r f n : Nat) (hn : n ≤ r) {es t}
    (h : Expanded ⟨l,r-n,f+n⟩ es t) : Expanded ⟨l,r,f⟩ es t := by
  induction n generalizing r f with
  | zero => simpa using h
  | succ n ih =>
      cases r with
      | zero => omega
      | succ r =>
          apply Expanded.tap
          apply ih r (f+1) (by omega)
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Every collapsed resource trace has an expanded realization that activates
exactly the mana being spent and ends with an empty floating pool. -/
theorem expand {l r es lt rt} (h : Collapsed l r es lt rt) :
    Expanded ⟨l,r,0⟩ es ⟨lt,rt,0⟩ := by
  induction h with
  | nil => exact .nil _
  | spend hn h ih =>
      apply activate _ _ 0 _ hn
      apply Expanded.spend (by simp)
      simpa using ih
  | boundary h ih => exact .boundary ih
  | land h ih => exact .land ih
  | untap h ih => exact .untap ih

/-- Equality of finite resource-event languages, not equality of final tapped
boards or menus. Both directions allow any number of phase boundaries. -/
theorem language (l r : Nat) (es : List Event) :
    (∃ t, Expanded ⟨l,r,0⟩ es t) ↔
    (∃ lt rt, Collapsed l r es lt rt) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨rt,ht,_⟩ := erase h r (by simp)
    exact ⟨t.lands,rt,ht⟩
  · rintro ⟨lt,rt,h⟩
    exact ⟨⟨lt,rt,0⟩,expand h⟩

/-- Connect the resource cost to the actual extracted payment decision for a
monocolored supported board, without assuming that payment succeeds. -/
theorem payment_budget (g : Game) (c : cards.Card) (hc : c.val < 52)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40)
    (hcards : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val,
      p.card.val < 52)
    (hm : ManaChoices.Monocolor
      (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val (Mana.facts c).color) :
    Game.legacy_payment g c ⦃ result => result.isSome = true ↔
      (Mana.facts c).colored.val + (Mana.facts c).generic.val ≤
        (Mana.scanned (Mana.availableAt
          (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val)
          (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length).length ⦄ := by
  apply WP.spec_mono (Mana.payment_checked g c (by omega) hb hcards)
  intro result h
  rw [h.1]
  unfold Mana.Payable
  have he := funext (ManaChoices.matching_mono _ _ hm)
  rw [he]
  change (_ ≤ _ ∧ _ ≤ _) ↔ _ ≤ _
  simp only [alloc.vec.Vec.length] at *
  omega

/-- A single spending event exists exactly when the collapsed budget permits it. -/
theorem single_spend (l r n : Nat) :
    (∃ lt rt, Collapsed l r [.spend n] lt rt) ↔ n ≤ r := by
  constructor
  · rintro ⟨lt,rt,h⟩
    cases h with
    | spend hn _ => exact hn
  · intro hn
    exact ⟨l,r-n,.spend hn (.nil _ _)⟩

def ready (g : Game) : Nat :=
  (Mana.scanned (Mana.availableAt
    (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val)
    (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length).length

def cost (c : cards.Card) : Nat :=
  (Mana.facts c).colored.val + (Mana.facts c).generic.val

/-- The legacy selector requires both enough matching colored sources and an
explicit total-resource activation/spending trace. The color condition remains
observable in this contract; total mana alone does not imply mixed-color payment. -/
def Payment (g : Game) (c : cards.Card) (result : Option (alloc.vec.Vec Usize)) : Prop :=
  result.isSome = true ↔
    (Mana.facts c).colored.val ≤
      (Mana.scanned (Mana.matchingAt
        (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val (Mana.facts c).color)
        (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length).length ∧
    ∃ t, Expanded ⟨ready g,ready g,0⟩ [.spend (cost c)] t

/-- Actual extraction checks colored and total resources for every supported
    deck, including the mixed-color spell fixture. -/
theorem payment_trace {decks g} (h : ActivatedInvariant.Domain decks g)
    (c : cards.Card) (hc : c ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.val) :
    Game.legacy_payment g c ⦃ r => Payment g c r ⦄ := by
  have card : c.val < 52 := by
    apply ActivatedInventory.supported_legacy decks g h.structural.inventory h.structural.legacy g.active c
    simp only [ActivatedInventory.inventory,InteractionInventory.seatCards,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl hc)))
  apply WP.spec_mono (Mana.payment_checked g c card
    (ActivatedAttack.board_bound decks g h.structural.inventory g.active)
    (ActivatedAttack.board_cards decks g h.structural.inventory h.structural.legacy g.active))
  intro result hr
  unfold Payment
  rw [language,single_spend]
  exact hr.1

/-- No monocolor, card-bound or successful-payment premise is supplied per move:
all come from the extracted constructor and preserved history invariant. -/
theorem initialized_payment (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ c, c ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.val →
        Game.legacy_payment g c ⦃ r => Payment g c r ⦄ ⦄ := by
  apply WP.spec_mono (ActivatedCoreHistory.initialized seed decks legacy xs)
  rintro g ⟨_,h⟩ c hc
  exact payment_trace h c hc

end
end ManaTrace
