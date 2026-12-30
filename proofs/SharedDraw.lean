import SharedDrawFrame
import SharedPriorityWindows
import TurnDraw

open Aeneas Aeneas.Std mtg_engine
namespace SharedDraw
open OpeningTransition InteractionDraw

theorem zones (g r : Game) (effect : TurnDraw.Effect g r) : SharedDrawFrame.Zones g r := by
  rcases effect with ⟨empty,rfl⟩ | ⟨library,hand,c,lib,cards,rfl⟩
  · exact ⟨fun _ => List.Perm.refl _,fun _ => rfl,fun _ => rfl,rfl,rfl,rfl⟩
  · have moved : (hand.val ++ library.val).Perm ((activeSeat g).hand.val ++ (activeSeat g).library.val) := by
      rw [cards,← lib]
      simpa only [List.append_assoc] using (List.perm_append_comm : ([c] ++ library.val).Perm (library.val ++ [c])).append_left (activeSeat g).hand.val
    refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
    · intro i
      fin_cases i <;> cases active : g.active <;>
        simp [activeSeat,TwoDeck.atPlayer,TwoDeck.player,actorIndex,active,Array.set_val_eq] at moved ⊢
      all_goals exact moved
    all_goals
      intro i
      fin_cases i <;> cases active : g.active <;>
        simp [activeSeat,TwoDeck.atPlayer,TwoDeck.player,actorIndex,active,Array.set_val_eq]

theorem fields (g r : Game) (effect : TurnDraw.Effect g r) :
    r.turn = g.turn ∧ r.phase = .Main1 ∧ r.priority_point = g.priority_point ∧
    r.active = g.active ∧ r.actor = g.actor ∧ r.priority = g.priority ∧ r.mana = g.mana ∧
    ∀ p, (AdvancedResolve.seatAt r p).life = (AdvancedResolve.seatAt g p).life := by
  rcases effect with ⟨empty,rfl⟩ | ⟨library,hand,c,lib,cards,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro p
    cases active : g.active <;> cases p <;>
      simp [AdvancedResolve.seatAt,activeSeat,TwoDeck.atPlayer,TwoDeck.player,actorIndex,active,Array.set_val_eq]

@[step] theorem draws (decks : Player → cards.Deck) (g : Game)
    (before : SharedPriorityCore.Core decks g) (phase : g.phase = .Main1)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.draw_for_turn g ⦃ r => TurnDraw.Effect g r ∧ SharedPriorityCore.Core decks r ⦄ := by
  have bounds := SharedInventory.total decks g before.inventory g.active
  have hand : (activeSeat g).hand.length ≤ 40 := by
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at bounds
    change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.length ≤ 40
    change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.val.length ≤ 40
    omega
  have library : (activeSeat g).library.length ≤ 40 := by
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at bounds
    change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.val.length ≤ 40
    omega
  apply WP.spec_mono (TurnDraw.draws g hand library)
  intro r effect
  have frame := zones g r effect
  have exactState := SharedDrawFrame.preserves decks g r before.toExact frame
  obtain ⟨turn,nextPhase,point,active,actor,priority,pools,life⟩ := fields g r effect
  have protocol : SharedProtocol.Valid r := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [priority,active] using before.protocol.active
    · intro pending
      rw [frame.triggers] at pending
      simpa only [priority,active] using before.protocol.pending pending
    · intro p owner
      rw [frame.triggers] at owner
      simpa only [actor] using before.protocol.triggerActor p owner
    · intro absent hasPriority
      rw [frame.triggers] at absent
      have old : InteractionInvariant.HasPriority g := by
        simpa only [InteractionInvariant.HasPriority,point,nextPhase,← phase] using hasPriority
      simpa only [priority,actor] using before.protocol.ordinary absent old
  have clock : SharedExactClock.WindowValid r := by
    intro p
    have bound := before.clock p
    simp only [SharedExactClock.windowCeiling,SharedExactClock.ceiling,phase,SharedExactClock.allowance] at bound
    simpa only [SharedExactClock.windowCeiling,SharedExactClock.ceiling,nextPhase,SharedExactClock.allowance,
      life,turn,point] using bound
  exact ⟨effect,⟨⟨exactState,SharedPotential.reset decks r exactState.inventory exactState.resources.1
    (by rw [frame.stack]; exact empty) (by intro i; rw [pools]; exact mana i)⟩,protocol,clock⟩⟩

#print axioms zones
#print axioms draws
end SharedDraw
