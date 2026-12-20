import InteractionResolutionState
import InteractionEffectFrames

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResolutionFrames
open InteractionResolutionState

def Frame (before after : Game) : Prop :=
  after = {before with seats := after.seats,combat := after.combat} ∧
  ∀ p : Player,
    (TwoDeck.atPlayer after.seats (TwoDeck.player p)).life = (TwoDeck.atPlayer before.seats (TwoDeck.player p)).life ∧
    (TwoDeck.atPlayer after.seats (TwoDeck.player p)).hand = (TwoDeck.atPlayer before.seats (TwoDeck.player p)).hand ∧
    (TwoDeck.atPlayer after.seats (TwoDeck.player p)).library = (TwoDeck.atPlayer before.seats (TwoDeck.player p)).library ∧
    (TwoDeck.atPlayer after.seats (TwoDeck.player p)).board.val.Sublist
      (TwoDeck.atPlayer before.seats (TwoDeck.player p)).board.val

theorem removed (s r : Seat) (h : Removed s r) :
    r.life = s.life ∧ r.hand = s.hand ∧ r.library = s.library ∧ r.board.val.Sublist s.board.val := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rw [h.2.2.2.2]
  exact List.filter_sublist

/-- Actual simultaneous lethal removals and combat pruning change no time,
    control, mana or stack field and only remove existing battlefield objects. -/
theorem post {after spell pruned} (h : Post after spell pruned) : Frame after pruned := by
  obtain ⟨grave,r0,r1,hgrave,h0,h1,frame,combat⟩ := h
  have zero := removed _ _ h0
  have one := removed _ _ h1
  constructor
  · rw [frame]
    rfl
  · intro p
    rw [frame]
    cases p
    · cases controller : spell.controller <;> simpa [cleared,seated,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,OpeningTransition.actorIndex,controller] using zero
    · cases controller : spell.controller <;> simpa [cleared,seated,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,OpeningTransition.actorIndex,controller] using one

theorem origin {g after spell pruned targets first second}
    (effect : InteractionEffects.Effects g targets first second after)
    (h : Post after spell pruned) (player : Player) (p : Permanent)
    (member : p ∈ (TwoDeck.atPlayer pruned.seats (TwoDeck.player player)).board.val) :
    ∃ old ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val,
      InteractionEffectFrames.shape old = InteractionEffectFrames.shape p := by
  exact InteractionEffectFrames.origin effect player p (((post h).2 player).2.2.2.subset member)

theorem life {g after spell pruned targets first second}
    (effect : InteractionEffects.Effects g targets first second after) (h : Post after spell pruned)
    (player : Player) :
    (TwoDeck.atPlayer pruned.seats (TwoDeck.player player)).life.val ≤
      (TwoDeck.atPlayer g.seats (TwoDeck.player player)).life.val := by
  rw [((post h).2 player).1]
  exact ((InteractionEffectFrames.effects effect).2 player).1

end InteractionResolutionFrames
