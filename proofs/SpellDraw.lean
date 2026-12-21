import SpellCharacteristics
import Opening
import InteractionActivation

open Aeneas Aeneas.Std mtg_engine
namespace SpellDraw

/-- Drawing transfers a card rather than creating or destroying inventory. -/
def inventory (s : Seat) := s.hand.val ++ s.library.val

/-- One successful draw preserves ordered library remainder and appends the
    last library card to the hand. The failure flag is sticky. -/
@[step] theorem draw_step (amount n : U16) (s : Seat) (failed : Bool)
    (hn : n.val < amount.val) (hl : 0 < s.library.length)
    (hlib : s.library.length ≤ 40) (hh : s.hand.length < 80) :
    spells.Game.execute_instruction_loop0.body (.Fixed amount) s failed n ⦃ r =>
      ∃ (after : Seat) (next : U16) (card : cards.Card),
        r = .cont (after, failed, next) ∧ next.val = n.val + 1 ∧
        after.library.val ++ [card] = s.library.val ∧
        after.hand.val = s.hand.val ++ [card] ∧
        after = {s with hand := after.hand, library := after.library} ∧
        (inventory after).Perm (inventory s) ⦄ := by
  unfold spells.Game.execute_instruction_loop0.body
  simp only [SpellCharacteristics.quantity_refines, bind_ok]
  have hlt : n < amount := by scalar_tac
  simp only [hlt, ↓reduceIte]
  step with Opening.pop_spec s.library hl hlib as ⟨card, rest, drawn, hd, hr⟩
  simp only [hd]
  step as ⟨hand, hhand⟩
  step as ⟨next, hnext⟩
  refine ⟨{s with hand, library := rest}, next, drawn, rfl, hnext, hr, hhand, rfl, ?_⟩
  simp only [inventory]
  rw [hhand, ← hr]
  simpa [List.append_assoc] using
    (List.perm_append_comm : ([drawn] ++ rest.val).Perm (rest.val ++ [drawn])).append_left s.hand.val

/-- A failed draw leaves all zones unchanged and records deck-out without
    short-circuiting the remaining draw attempts. -/
@[step] theorem empty_step (amount n : U16) (s : Seat) (failed : Bool)
    (hn : n.val < amount.val) (hl : s.library.val = []) :
    spells.Game.execute_instruction_loop0.body (.Fixed amount) s failed n ⦃ r =>
      ∃ next : U16, r = .cont (s, true, next) ∧ next.val = n.val + 1 ⦄ := by
  unfold spells.Game.execute_instruction_loop0.body
  simp only [SpellCharacteristics.quantity_refines, bind_ok]
  have hlt : n < amount := by scalar_tac
  have hz : s.library.length = 0 := by change s.library.val.length = 0; simp [hl]
  simp only [hlt, ↓reduceIte, pop_card, alloc.vec.Vec.is_empty, hz, decide_true, bind_ok]
  step as ⟨next, hnext⟩
  exact ⟨next, rfl, hnext⟩

@[simp] theorem finished (amount n : U16) (s : Seat) (failed : Bool)
    (hn : amount.val ≤ n.val) :
    spells.Game.execute_instruction_loop0.body (.Fixed amount) s failed n =
      .ok (.done (s, failed)) := by
  have hnot : ¬n < amount := by scalar_tac
  simp only [spells.Game.execute_instruction_loop0.body, SpellCharacteristics.quantity_refines,
    bind_ok, hnot, ↓reduceIte]

/-- The runtime pops from the library's end and appends to the hand. This
    ordered witness is stronger than conservation or the number of draws. -/
def Ordered (initial after : Seat) : Prop :=
  ∃ drawn : List cards.Card, initial.library.val = after.library.val ++ drawn.reverse ∧
    after.hand.val = initial.hand.val ++ drawn

def DrawState (initial after : Seat) (failed : Bool) (attempts : Nat) : Prop :=
  after.library.length = initial.library.length - attempts ∧
  after.hand.length = initial.hand.length + min attempts initial.library.length ∧
  failed = decide (initial.library.length < attempts) ∧
  after.life = initial.life ∧ after.graveyard = initial.graveyard ∧ after.board = initial.board ∧
  (inventory after).Perm (inventory initial) ∧ Ordered initial after

/-- The actual extracted loop attempts every draw, preserves inventory, and
    reports failure precisely when requests exceed the remaining library. -/
@[step] theorem draw_loop (amount : U16) (initial : Seat)
    (hl : initial.library.length ≤ 40)
    (hc : initial.hand.length + initial.library.length ≤ 80) :
    spells.Game.execute_instruction_loop0 (.Fixed amount) initial false 0#u16 ⦃ r =>
      DrawState initial r.1 r.2 amount.val ⦄ := by
  unfold spells.Game.execute_instruction_loop0
  apply loop.spec_decr_nat
    (fun x => amount.val - x.2.2.val)
    (fun x => x.2.2.val ≤ amount.val ∧ DrawState initial x.1 x.2.1 x.2.2.val)
  · rintro ⟨seat, failed, n⟩ ⟨hn,hs⟩
    dsimp only at hn hs ⊢
    by_cases hlt : n.val < amount.val
    · by_cases hlib : 0 < seat.library.length
      · have hb : seat.library.length ≤ 40 := by have := hs.1; omega
        have hh : seat.hand.length < 80 := by have := hs.1; have := hs.2.1; omega
        apply WP.spec_mono (draw_step amount n seat failed hlt hlib hb hh)
        rintro result ⟨after,next,card,rfl,hnext,hrest,hhand,hframe,hperm⟩
        simp only
        have hlength := congrArg List.length hrest
        have hhandlen := congrArg List.length hhand
        simp only [List.length_append, List.length_singleton] at hlength hhandlen
        change after.library.length + 1 = seat.library.length at hlength
        change after.hand.length = seat.hand.length + 1 at hhandlen
        rcases hs with ⟨hsl,hsh,hsf,hslife,hsgrave,hsboard,hsperm,hsorder⟩
        refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, hperm.trans hsperm, ?_⟩, by omega⟩
        · omega
        · omega
        · have hz : ¬initial.library.length < n.val := by omega
          have hznext : ¬initial.library.length < next.val := by omega
          simpa [hz, hznext] using hsf
        · rw [hframe]; exact hslife
        · rw [hframe]; exact hsgrave
        · rw [hframe]; exact hsboard
        · obtain ⟨drawn,library,hand⟩ := hsorder
          refine ⟨drawn ++ [card],?_,?_⟩
          · rw [library,← hrest]
            simp [List.reverse_append,List.append_assoc]
          · rw [hhand,hand,List.append_assoc]
      · have hempty : seat.library.val = [] := by
          apply List.eq_nil_of_length_eq_zero
          change seat.library.length = 0
          omega
        apply WP.spec_mono (empty_step amount n seat failed hlt hempty)
        rintro result ⟨next,rfl,hnext⟩
        simp only
        rcases hs with ⟨hsl,hsh,hsf,hslife,hsgrave,hsboard,hsperm,hsorder⟩
        refine ⟨⟨by omega, ?_, ?_, ?_, hslife, hsgrave, hsboard, hsperm, hsorder⟩, by omega⟩
        · omega
        · omega
        · have hfailed : initial.library.length < next.val := by omega
          simp [hfailed]
    · rw [finished amount n seat failed (by omega)]
      simp only [WP.spec_ok]
      have heq : n.val = amount.val := by omega
      simpa [heq] using hs
  · simp [DrawState, inventory,Ordered]

/-- Identical input zones and draw quantity produce identical ordered output
    zones, even when the last successful draw is followed by deck-out. -/
theorem ordered_unique {initial other a b : Seat} {fa fb : Bool} {attempts : Nat}
    (library : initial.library = other.library) (hand : initial.hand = other.hand)
    (left : DrawState initial a fa attempts) (right : DrawState other b fb attempts) :
    a.library = b.library ∧ a.hand = b.hand ∧ fa = fb := by
  obtain ⟨drawn,la,ha⟩ := left.2.2.2.2.2.2.2
  obtain ⟨drawn',lb,hb⟩ := right.2.2.2.2.2.2.2
  have lengths : a.library.val.length = b.library.val.length := by
    change a.library.length = b.library.length
    rw [left.1,right.1,library]
  have split : a.library.val ++ drawn.reverse = b.library.val ++ drawn'.reverse := by
    rw [← la,← lb,library]
  have remaining : a.library = b.library := by
    apply alloc.vec.Vec.ext
    exact List.append_inj_left split lengths
  have draws : drawn = drawn' := List.reverse_injective (List.append_inj_right split lengths)
  refine ⟨remaining,?_,?_⟩
  · apply alloc.vec.Vec.ext
    rw [ha,hb,hand,draws]
  · rw [left.2.2.1,right.2.2.1,library]

/-- The draw instruction uses the stack object's controller, independently of
    the actor and target-legality flags, and preserves every other game field. -/
@[step] theorem instruction (g : Game) (spell : StackSpell) (amount : U16)
    (first second : Bool)
    (hl : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).library.length ≤ 40)
    (hc : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).hand.length +
      (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).library.length ≤ 80) :
    spells.Game.execute_instruction g spell (.Draw .Controller (.Fixed amount)) first second ⦃ r =>
      ∃ after : Seat,
        DrawState (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)) after r.1 amount.val ∧
        r.2 = {g with seats := g.seats.set (OpeningTransition.actorIndex spell.controller) after} ⦄ := by
  unfold spells.Game.execute_instruction
  simp only [SpellCharacteristics.controller_refines, OpeningTransition.player_index_exact, bind_ok]
  have hi := OpeningTransition.actor_index_bound spell.controller
  step as ⟨seat, back, hs, hback⟩
  have he : seat = TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) := by
    cases hp : spell.controller <;>
      simpa [OpeningTransition.actorIndex, TwoDeck.atPlayer, TwoDeck.player, hp] using hs
  rw [he]
  step with draw_loop amount _ hl hc as ⟨after,failed,hd⟩
  exact ⟨after, hd, by simp only [hback]⟩

#print axioms instruction

#print axioms draw_loop

#print axioms draw_step
#print axioms empty_step
#print axioms finished
end SpellDraw
