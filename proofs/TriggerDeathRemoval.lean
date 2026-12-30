import TriggerDeathCapture
import TokenCreditDeaths

open Aeneas Aeneas.Std mtg_engine
namespace TriggerDeathRemoval
noncomputable section

def SeatEffect (before after : Seat) (dt : Array Bool 240#usize) : Prop :=
  after.life = before.life ∧ after.hand = before.hand ∧ after.library = before.library ∧
  after.graveyard.val = before.graveyard.val ++ AdvancedDeaths.deaths dt before.board.val ∧
  after.board.val = AdvancedDeaths.survivors dt before.board.val

def Effect (g after : Game) (dt : Array Bool 240#usize) : Prop :=
  ∃ (batch : triggers.Batch) (s0 s1 : Seat),
    batch.pending.val = g.triggers.pending.val ++ TriggerDeathScan.entries dt .One g.seats[0].board.val ++
      TriggerDeathScan.entries dt .Two g.seats[1].board.val ∧
    SeatEffect g.seats[0] s0 dt ∧ SeatEffect g.seats[1] s1 dt ∧
    after = {g with triggers := batch,seats := (g.seats.set 0#usize s0).set 1#usize s1}

private theorem index_eq (a : Array Seat 2#usize) (i : Usize) (hi : i.val < 2) :
    Array.index_mut_usize a i = .ok (a.val[i.val]'(by simpa using hi), a.set i) := by
  have checked := Array.index_mut_usize_spec a i (by simpa using hi)
  cases result : Array.index_mut_usize a i using Result.cases <;> simp_all [WP.uncurry']
  apply Prod.ext <;> simp_all

/-- The shared Rust operation captures both boards, then removes all lethal
objects. Event snapshots survive; tokens disappear without graveyard cards. -/
@[step] theorem removes (g : Game) (dt : Array Bool 240#usize)
    (room : g.triggers.pending.length + g.seats[0].board.length + g.seats[1].board.length < Usize.max)
    (boards : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240)
    (graves : ∀ i : Fin 2, g.seats.val[i.val].graveyard.length ≤ 40)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 60)
    (identities : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id.val < 240)
    (toughness : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, PermanentToughness.Bounds p) :
    triggers.Game.remove_lethal_with_triggers g dt ⦃ r => Effect g r dt ⦄ := by
  unfold triggers.Game.remove_lethal_with_triggers
  step with TriggerDeathCapture.both g dt room cards identities toughness as ⟨captured,batch,result,pending⟩
  rw [result]
  simp only [index_eq _ 0#usize (by decide),show (0#usize).val = 0 from rfl,bind_ok]
  step with AdvancedDeaths.remove_checked_expanded g.seats.val[0] dt (boards 0) (graves 0)
    (cards 0) (identities 0) (toughness 0) as ⟨s0,life0,hand0,lib0,grave0,board0⟩
  simp only [index_eq _ 1#usize (by decide),show (1#usize).val = 1 from rfl,bind_ok]
  have seatOne : (g.seats.set 0#usize s0).val[1] = g.seats.val[1] := by simp [Array.set_val_eq]
  rw [seatOne]
  step with AdvancedDeaths.remove_checked_expanded g.seats.val[1] dt (boards 1) (graves 1)
    (cards 1) (identities 1) (toughness 1) as ⟨s1,life1,hand1,lib1,grave1,board1⟩
  exact ⟨batch,s0,s1,pending,⟨life0,hand0,lib0,grave0,board0⟩,⟨life1,hand1,lib1,grave1,board1⟩,rfl⟩

/-- Capture transfers latent credits; removal consumes their physical sources.
The combined shared operation exactly preserves remaining allocation credits. -/
theorem credits (g after : Game) (dt : Array Bool 240#usize) (effect : Effect g after dt) :
    TokenCapacity.remaining after = TokenCapacity.remaining g ∧ after.next_id = g.next_id := by
  obtain ⟨batch,s0,s1,pending,h0,h1,rfl⟩ := effect
  have one := TokenCreditDeaths.partition dt .One g.seats[0].board.val
  have two := TokenCreditDeaths.partition dt .Two g.seats[1].board.val
  constructor
  · simp only [TokenCapacity.remaining,TokenCapacity.seat,Array.set_val_eq]
    simp [h0.2.1,h0.2.2.1,h0.2.2.2.2,h1.2.1,h1.2.2.1,h1.2.2.2.2,pending,
      List.map_append,List.sum_append,TokenCreditDeaths.entries,TriggerDeathScan.entries] at one two ⊢
    omega
  · rfl

structure Ready (g : Game) : Prop where
  room : g.triggers.pending.length + g.seats[0].board.length + g.seats[1].board.length < Usize.max
  boards : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240
  graves : ∀ i : Fin 2, g.seats.val[i.val].graveyard.length ≤ 40
  cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 60
  identities : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id.val < 240
  toughness : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, PermanentToughness.Bounds p

@[step] theorem preserves (g : Game) (dt : Array Bool 240#usize)
    (ready : Ready g) (budget : TokenCapacity.Budget g) :
    triggers.Game.remove_lethal_with_triggers g dt ⦃ r =>
      Effect g r dt ∧ TokenCapacity.Budget r ⦄ := by
  apply WP.spec_mono (removes g dt ready.room ready.boards ready.graves ready.cards ready.identities ready.toughness)
  intro r effect
  have frame := credits g r dt effect
  refine ⟨effect,?_⟩
  simpa only [TokenCapacity.Budget,frame.1,frame.2] using budget

#print axioms preserves

#print axioms removes
#print axioms credits
end
end TriggerDeathRemoval
