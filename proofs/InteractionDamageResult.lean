import InteractionDamageCombat
import InteractionDamageState
import InteractionInventoryBridge

open Aeneas Aeneas.Std mtg_engine
namespace InteractionDamageResult
open InteractionResolutionState

def completed (g : Game) : Game := {InteractionDamageResolution.finish g with actor := g.active}

theorem abstract_completed (g : Game) (live : g.outcome = none) :
    TwoDeck.abstract (completed g) =
      {TwoDeck.abstract g with
        actor := TwoDeck.player g.active,
        outcome := InteractionDamageState.outcome (TwoDeck.abstract g).seats} := by
  have zero : g.seats[0].life = 0#u16 ↔ g.seats[0].life.val = 0 := by scalar_tac
  have one : g.seats[1].life = 0#u16 ↔ g.seats[1].life.val = 0 := by scalar_tac
  by_cases z : g.seats[0].life = 0#u16 <;> by_cases o : g.seats[1].life = 0#u16
  all_goals
    simp_all [completed,InteractionDamageResolution.finish,TwoDeck.abstract,TwoDeck.player,
      TwoDeck.loss,InteractionDamageState.outcome,TwoDeck.seat,TwoDeck.atPlayer]

theorem abstract_result {decks g rest spell targets first second after pruned}
    (h : DeploymentInvariant.Inv decks g) (live : g.outcome = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (effect : InteractionEffects.Effects (InteractionStack.popped g rest) targets first second after)
    (post : Post after spell pruned) :
    TwoDeck.abstract (completed pruned) =
      InteractionDamageState.resolved (TwoDeck.abstract g) (TwoDeck.abstract pruned).seats
        (TwoDeck.abstract pruned).combat
        (rest.val.map (fun spell => (spell.card.val,TwoDeck.player spell.controller))) := by
  have outcome : pruned.outcome = none := by rw [InteractionDamageCombat.frame effect post]; exact live
  rw [abstract_completed pruned outcome,InteractionDamageCombat.frame effect post]
  simp [TwoDeck.abstract,InteractionDamageState.resolved,InteractionStack.popped,stack,
    InteractionEndCombat.active h]

theorem seats {decks g rest spell targets first second after pruned}
    (h : DeploymentInvariant.Inv decks g)
    (effect : InteractionEffects.Effects (InteractionStack.popped g rest) targets first second after)
    (post : Post after spell pruned)
    (conserved : InteractionInventory.Conserved (fun p => decks (TwoDeck.player p)) pruned)
    (stable : ∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
      AdvancedDeaths.dead (Array.repeat 240#usize false) p = false) :
    ∀ p : TwoDeck.Player, TwoDeck.seatValid (decks p) ((TwoDeck.abstract pruned).seats p)
      (((TwoDeck.abstract pruned).stack.filter (fun spell => spell.2 == p)).map Prod.fst) := by
  have cards := InteractionInventoryBridge.cards conserved
  have bounds := InteractionDamageBoard.boards h effect post stable
  have lives := InteractionResolutionFrames.life effect post
  intro p
  have count := (cards p).length_eq
  simp only [TwoDeck.allCards,List.length_append,List.length_map,DeploymentState.deck_length] at count
  refine ⟨cards p,?_,by omega,by omega,by omega,by omega,?_⟩
  · have before := (h.valid.1 p).2.1
    cases p
    · exact (lives .One).trans before
    · exact (lives .Two).trans before
  · intro permanent member
    change permanent ∈ (TwoDeck.atPlayer pruned.seats p).board.val.map TwoDeck.permanent at member
    obtain ⟨raw,raw_member,equal⟩ := List.mem_map.mp member
    rw [← equal]
    cases p
    · exact bounds .One raw raw_member
    · exact bounds .Two raw raw_member

end InteractionDamageResult
