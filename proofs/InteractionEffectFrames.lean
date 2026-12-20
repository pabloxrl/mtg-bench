import InteractionEffects

open Aeneas Aeneas.Std mtg_engine
namespace InteractionEffectFrames
open InteractionCreatureTargets InteractionCreatureDamage

def shape (p : Permanent) : TwoDeck.Permanent := {TwoDeck.permanent p with damage := 0}

def SeatFrame (before after : Seat) : Prop :=
  after.life.val ≤ before.life.val ∧ after.board.val.map shape = before.board.val.map shape

theorem seat_frame {before after id amount} (h : SeatEffect before after id amount) : SeatFrame before after := by
  refine ⟨by rw [h.1],?_⟩
  change after.board.val.map shape = before.board.val.map shape
  have boards := congrArg (List.map (fun p : TwoDeck.Permanent => {p with damage := 0})) h.2.2.2.2
  unfold shape TwoDeck.permanent
  simpa [List.map_map,Function.comp_def,marked,TwoDeck.permanent] using boards

def Frames (g r : Game) : Prop :=
  InteractionEffects.Frame g r ∧
  ∀ p : Player, SeatFrame (TwoDeck.atPlayer g.seats (TwoDeck.player p)) (TwoDeck.atPlayer r.seats (TwoDeck.player p))

theorem one {g r target amount} (effect : Effect g target amount r) : Frames g r := by
  refine ⟨InteractionEffects.effect_frame g r target amount effect,?_⟩
  intro p
  cases target with
  | Player player =>
    obtain ⟨life,value,rfl⟩ := effect
    cases player <;> cases p <;>
      simp [SeatFrame,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] at value ⊢
    all_goals omega
  | Creature id =>
    simp only [Effect] at effect
    split at effect
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      cases p
      · simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using seat_frame h0
      · simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using seat_frame h1
    · subst r
      exact ⟨Nat.le_refl _,rfl⟩

theorem trans {g middle r} (first : Frames g middle) (second : Frames middle r) : Frames g r := by
  refine ⟨InteractionEffects.frame_trans g middle r first.1 second.1,?_⟩
  intro p
  exact ⟨(second.2 p).1.trans (first.2 p).1,(second.2 p).2.trans (first.2 p).2⟩

/-- Ordered spell instructions only reduce life and alter damage marks;
    control, identities, tap/sickness flags, and all zones retain their frames. -/
theorem effects {g r targets first second} (effect : InteractionEffects.Effects g targets first second r) : Frames g r := by
  cases targets with
  | None =>
    subst r
    exact ⟨⟨rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩,fun _ => ⟨Nat.le_refl _,rfl⟩⟩
  | One target => exact one effect
  | Two a b =>
    obtain ⟨middle,hfirst,hsecond⟩ := effect
    exact trans (one hfirst) (one hsecond)

theorem origin {g r targets first second} (effect : InteractionEffects.Effects g targets first second r)
    (player : Player) (p : Permanent) (member : p ∈ (TwoDeck.atPlayer r.seats (TwoDeck.player player)).board.val) :
    ∃ old ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val, shape old = shape p := by
  have mapped : shape p ∈ (TwoDeck.atPlayer r.seats (TwoDeck.player player)).board.val.map shape :=
    List.mem_map.mpr ⟨p,member,rfl⟩
  rw [(effects effect).2 player |>.2] at mapped
  exact List.mem_map.mp mapped

end InteractionEffectFrames
