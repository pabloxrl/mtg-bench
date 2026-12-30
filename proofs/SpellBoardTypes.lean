import SpellObjects
import OpeningInvariant
import InteractionCleanup

open Aeneas Aeneas.Std mtg_engine
namespace SpellBoardTypes

/-- Every selected battlefield definition survives expiration of positive buffs.
    Spell cards in other zones do not imply battlefield support. -/
def Allowed (card : Nat) : Prop := TwoDeck.land card ∨ 0 < TwoDeck.toughness card

def Valid (g : Game) : Prop :=
  ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, Allowed p.card.val

theorem at_player (g : Game) (h : Valid g) (player : Player)
    (p : Permanent) (hp : p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val) :
    Allowed p.card.val := by
  cases player
  · exact h 0 p hp
  · exact h 1 p hp

theorem cards (g r : Game) (h : Valid g)
    (sub : ∀ i : Fin 2,
      r.seats.val[i.val].board.val.map (fun p => p.card.val) ⊆
        g.seats.val[i.val].board.val.map (fun p => p.card.val)) : Valid r := by
  intro i p hp
  obtain ⟨q,hq,same⟩ := List.mem_map.mp (sub i (List.mem_map.mpr ⟨p,hp,rfl⟩))
  exact same ▸ h i q hq

theorem seats_eq (g r : Game) (h : Valid g) (same : r.seats = g.seats) : Valid r := by
  intro i p hp
  exact h i p (by simpa only [same] using hp)

theorem keys (g r : Game) (h : Valid g)
    (sub : ∀ i : Fin 2, (r.seats.val[i.val].board.val.map SpellObjects.key).Sublist
      (g.seats.val[i.val].board.val.map SpellObjects.key)) : Valid r := by
  intro i p hp
  obtain ⟨q,hq,same⟩ := List.mem_map.mp ((sub i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have card := congrArg Prod.snd same
  change q.card.val = p.card.val at card
  exact card ▸ h i q hq

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Valid g := by
  intro i p hp
  have empty := (h.seats i).board
  simp only [OpeningRound.get] at empty
  simp [empty] at hp

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Valid g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact opening _ g h

/-- Nonallocating programs transport existing object keys. Token creation
    requires a token-aware board-type composition instead. -/
theorem executed (g r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : Valid g)
    (nonalloc : SpellNoAllocation.Program program)
    (effect : SpellProgram.Executed g r spell program first second failed) : Valid r :=
  keys g r h (SpellObjects.executed g r spell program first second failed nonalloc effect)

theorem post (g r : Game) (spell : StackSpell) (h : Valid g)
    (effect : SpellPost.Post g spell r) : Valid r :=
  keys g r h (SpellObjects.post g r spell effect)

theorem finish (g : Game) (controller : Player) (failed : Bool) (h : Valid g) :
    Valid (SpellProgram.finish g controller failed) :=
  keys g _ h (SpellObjects.finish g controller failed)

theorem allocated (g : Game) (controller : Player) (after : Seat) (p : Permanent)
    (h : Valid g) (fresh : Allowed p.card.val)
    (board : after.board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).board.val ++ [p]) :
    Valid {g with seats := g.seats.set (OpeningTransition.actorIndex controller) after} := by
  intro i q hq
  fin_cases i <;> cases hc : controller
  all_goals
    simp [OpeningTransition.actorIndex,Array.set_val_eq,board,TwoDeck.atPlayer,TwoDeck.player,hc] at hq
  · rcases hq with hq | rfl
    · exact h 0 q hq
    · exact fresh
  · exact h 0 q hq
  · exact h 1 q hq
  · rcases hq with hq | rfl
    · exact h 1 q hq
    · exact fresh

theorem cleanup (g r : Game) (h : Valid g) (effect : InteractionCleanup.Effect g r) : Valid r := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · rw [effect]; exact h
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    have c0 : ∀ p ∈ s0.board.val, Allowed p.card.val := by
      intro p hp
      rw [h0.board] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact h 0 q hq
    have c1 : ∀ p ∈ s1.board.val, Allowed p.card.val := by
      intro p hp
      rw [h1.board] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact h 1 q hq
    have cr : ∀ p ∈ ready.board.val, Allowed p.card.val := by
      intro p hp
      rw [hr.board] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      split at hq <;> first | exact c0 q hq | exact c1 q hq
    intro i
    fin_cases i <;> cases ha : g.active
    all_goals simp [OpeningTransition.actorIndex,Foundation.other,Array.set_val_eq,ha]
    all_goals first | exact c0 | exact c1 | exact cr

#print axioms initialized
#print axioms executed
end SpellBoardTypes
