import ActivatedSeatFrames
import TurnDraw

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDraw
open OpeningTransition InteractionDraw ActivatedInventory
open InteractionInventory (seatCards)

theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedGameDomain.Domain decks g) (holder : g.priority.holder = g.actor)
    (effect : TurnDraw.Effect g r) : ActivatedGameDomain.Domain decks r := by
  rcases effect with ⟨empty,rfl⟩ | ⟨library,hand,c,lib,cards,rfl⟩
  · apply ActivatedSeatFrames.preserves decks g _ domain
    · exact domain.core.structural.inventory
    · exact fun _ => rfl
    · exact fun _ => rfl
    · exact fun _ => rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨domain.core.structural.protocol.active,fun _ => holder⟩
  · have moved : (hand.val ++ library.val).Perm ((activeSeat g).hand.val ++ (activeSeat g).library.val) := by
      rw [cards,← lib]
      simpa only [List.append_assoc] using (List.perm_append_comm : ([c] ++ library.val).Perm (library.val ++ [c])).append_left (activeSeat g).hand.val
    have inventory : Conserved decks {g with seats := g.seats.set (actorIndex g.active) {activeSeat g with library,hand},phase := .Main1} := by
      intro player
      have allcards := moved.append_right ((activeSeat g).graveyard.val ++ (activeSeat g).board.val.map Permanent.card ++ stackCards g.stack.val g.active)
      have perm : (ActivatedInventory.inventory {g with seats := g.seats.set (actorIndex g.active) {activeSeat g with library,hand},phase := .Main1} player).Perm (ActivatedInventory.inventory g player) := by
        cases active : g.active <;> cases player
        all_goals simp [ActivatedInventory.inventory,seatCards,activeSeat,TwoDeck.atPlayer,TwoDeck.player,
          actorIndex,active,Array.set_val_eq,List.append_assoc] at allcards ⊢
        all_goals exact allcards
      exact perm.trans (domain.core.structural.inventory player)
    apply ActivatedSeatFrames.preserves decks g _ domain inventory
    · intro i
      fin_cases i <;> cases active : g.active <;> simp [activeSeat,TwoDeck.atPlayer,TwoDeck.player,actorIndex,active,Array.set_val_eq]
    · intro i
      fin_cases i <;> cases active : g.active <;> simp [activeSeat,TwoDeck.atPlayer,TwoDeck.player,actorIndex,active,Array.set_val_eq]
    · intro i
      have hl := congrArg List.length lib
      have hh := congrArg List.length cards
      simp only [List.length_append,List.length_cons,List.length_nil] at hl hh
      fin_cases i <;> cases active : g.active <;>
        simp [SpellAllocation.remaining,activeSeat,TwoDeck.atPlayer,TwoDeck.player,actorIndex,active,Array.set_val_eq,alloc.vec.Vec.length] at hl hh ⊢
      all_goals omega
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨domain.core.structural.protocol.active,fun _ => holder⟩

@[step] theorem draws (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (holder : g.priority.holder = g.actor) :
    Game.draw_for_turn g ⦃ r => ActivatedGameDomain.Domain decks r ⦄ := by
  have total := ActivatedInventory.seat_total decks g domain.core.structural.inventory g.active
  have hand : (activeSeat g).hand.length ≤ 40 := by
    change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.length ≤ 40
    omega
  have library : (activeSeat g).library.length ≤ 40 := by
    change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.length ≤ 40
    omega
  apply WP.spec_mono (TurnDraw.draws g hand library)
  exact fun r effect => preserves decks g r domain holder effect

#print axioms preserves
#print axioms draws
end ActivatedDraw
