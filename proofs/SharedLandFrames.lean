import SpellNoAllocation
import SpellPost
import SharedStable

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandFrames

def key (p : Permanent) : Bool := !SharedStable.land p || p.damage.val == 0
def keys (g : Game) := g.seats.val[0].board.val.map key ++ g.seats.val[1].board.val.map key

def Retained (g after : Game) : Prop :=
  ∀ i : Fin 2, (after.seats.val[i.val].board.val.map key).Sublist (g.seats.val[i.val].board.val.map key)

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (h : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed after) :
    Retained g after := by
  obtain ⟨s,hd,rfl⟩ := h
  intro i
  fin_cases i <;> cases hc : spell.controller <;>
    simp [hd.2.2.2.2.2.1,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc]

theorem destroy (g after : Game) (id : U8) (h : SpellDestroy.Destroyed g id after) : Retained g after := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  have sub0 := (List.filter_sublist (p := fun p : Permanent => !(p.id == id)) (l := g.seats.val[0].board.val)).map key
  have sub1 := (List.filter_sublist (p := fun p : Permanent => !(p.id == id)) (l := g.seats.val[1].board.val)).map key
  intro i
  fin_cases i
  · simpa [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.2,SpellDestroy.retained] using sub0
  · simpa [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h1.2,SpellDestroy.retained] using sub1

theorem modified_board (before after : alloc.vec.Vec Permanent) (change : spells.Modification) (id : U8)
    (h : SpellModify.BoardResult before after change id) : after.val.map key = before.val.map key := by
  unfold key
  have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => !(p.token.isNone && (p.card == 0 || p.card == 7 || p.card == 19 || p.card == 37)) || p.damage == 0)) h
  simpa [SpellModify.BoardResult,List.map_map,Function.comp_def,SpellModify.changed,TwoDeck.permanent,key,SharedStable.land,apply_ite] using mapped

theorem modify (g after : Game) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g after change id) : Retained g after := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  have e0 := modified_board _ _ _ _ h0
  have e1 := modified_board _ _ _ _ h1
  intro i
  fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,e0,e1]

theorem counter_board (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8)
    (h : CounterScan.BoardResult before after amount id) : after.val.map key = before.val.map key := by
  unfold key
  have mapped := congrArg (List.map (fun p : Permanent × Nat => key p.1)) h
  simpa [List.map_map,Function.comp_def,CounterScan.view,CounterScan.changed,key,SharedStable.land,apply_ite] using mapped

theorem counters (g after : Game) (id : U8) (amount : U16)
    (h : CounterInstruction.ModifiedGame g after amount id) : Retained g after := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  have e0 := counter_board _ _ _ _ h0
  have e1 := counter_board _ _ _ _ h1
  intro i
  fin_cases i <;> simp [CounterScan.withBoard,CounterEffect.seatAt,Array.set_val_eq,e0,e1]

/-- Physical lands retain zero damage through non-damage object frames. -/
def Valid (g : Game) : Prop := ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, key p = true

theorem retained (g after : Game) (before : Valid g)
    (effect : Retained g after) : Valid after := by
  intro i p member
  obtain ⟨old,oldMember,same⟩ := List.mem_map.mp ((effect i).subset (List.mem_map.mpr ⟨p,member,rfl⟩))
  rw [← same]
  exact before i old oldMember

theorem boards_eq (g after : Game) (before : Valid g)
    (boards : ∀ i : Fin 2, after.seats.val[i.val].board = g.seats.val[i.val].board) : Valid after := by
  intro i p member
  exact before i p (by simpa only [boards i] using member)

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Valid g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h i p member
  have empty := (h.seats i).board
  simp only [OpeningRound.get] at empty
  simp [empty] at member

#print axioms modified_board
#print axioms counters
end SharedLandFrames
