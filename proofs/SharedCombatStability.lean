import SharedNoncombat
import SharedStable
import SharedExactCombat
import SharedExactState
import SharedBoardTypeCombat
import TokenOriginCombat

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatStability
open AdvancedResolve SharedStable

/-- State-based removal establishes the stable damage predicate, including
terminal damage steps and tokens whose provenance is a noncreature card. -/
theorem stable (g r : Game) (effect : SharedCombatResolve.Effect g r) : Stable r := by
  obtain ⟨ledger,al,dl,m0,m1,cleared,_,_,_,_,_,removed,state⟩ := effect
  have after := SharedStable.removed _ cleared ledger.deathtouch removed
  rw [state]
  split_ifs <;> exact after

theorem seat_zero {s m r : Seat} {damage : Array U16 240#usize} {dt : Array Bool 240#usize}
    (marked : Marked s m damage) (removed : TriggerDeathRemoval.SeatEffect m r dt)
    (zero : ∀ p ∈ s.board.val, land p = true → p.damage.val = 0)
    (outside : ∀ p ∈ s.board.val, land p = true → CombatMark.amount damage p.id.val = 0) :
    ∀ q ∈ r.board.val, land q = true → q.damage.val = 0 := by
  intro q hq hland
  rw [removed.2.2.2.2] at hq
  have member : q ∈ m.board.val := (List.mem_filter.mp hq).1
  have mapped : TwoDeck.permanent q ∈ s.board.val.map (CombatMark.marked damage) := by
    rw [← marked.board]
    exact List.mem_map.mpr ⟨q,member,rfl⟩
  obtain ⟨p,hp,equal⟩ := List.mem_map.mp mapped
  have card := congrArg TwoDeck.Permanent.card equal
  have token := congrArg TwoDeck.Permanent.token equal
  have amount := congrArg TwoDeck.Permanent.damage equal
  change p.card.val = q.card.val at card
  change p.token = q.token at token
  change p.damage.val + CombatMark.amount damage p.id.val = q.damage.val at amount
  have pland : land p = true := by simpa [land,card,token] using hland
  rw [zero p hp pland,outside p hp pland] at amount
  exact amount.symm

set_option maxHeartbeats 1000000 in
/-- Land exclusion is a combat-membership obligation, explicitly separate
from damage arithmetic and the finite recipe resource bounds. -/
theorem lands (g r : Game) (domain : SharedCombatResolve.Domain g)
    (effect : SharedCombatResolve.Effect g r) (before : LandsZero g)
    (outside : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      land p = true → AdvancedNoncombat.Outside g p.id) : LandsZero r := by
  obtain ⟨ledger,al,dl,m0,m1,cleared,recorded,_,_,hm0,hm1,removal,state⟩ := effect
  have zero : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      land p = true → p.damage.val = 0 := by
    intro player
    cases player
    · exact before 0
    · exact before 1
  have unharmed : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      land p = true → CombatMark.amount ledger.damage p.id.val = 0 := by
    intro player p hp hl
    have bound := domain.ids player p hp
    have hz := SharedNoncombat.zero_damage g p.id bound (outside player p hp hl)
    rw [← recorded] at hz
    have hi : p.id.val < ledger.damage.val.length := by simpa using bound
    simpa [AdvancedLedger.abstract,CombatMark.amount,List.getElem?_eq_getElem hi] using hz
  have board0 := (hurt_properties g al dl .One).1
  have board1 := (hurt_properties g al dl .Two).1
  simp only [TwoDeck.player] at board0 board1
  obtain ⟨batch,s0,s1,pending,h0,h1,frame⟩ := removal
  have killed0 : TriggerDeathRemoval.SeatEffect m0 s0 ledger.deathtouch := by
    simpa [TriggerDeathRemoval.SeatEffect,Array.set_val_eq] using h0
  have killed1 : TriggerDeathRemoval.SeatEffect m1 s1 ledger.deathtouch := by
    simpa [TriggerDeathRemoval.SeatEffect,Array.set_val_eq] using h1
  have one := seat_zero hm0 killed0 (by rw [board0]; exact zero .One)
    (by rw [board0]; exact unharmed .One)
  have two := seat_zero hm1 killed1 (by rw [board1]; exact zero .Two)
    (by rw [board1]; exact unharmed .Two)
  have after : LandsZero cleared := by
    rw [frame]
    intro i
    fin_cases i
    · simpa [Array.set_val_eq] using one
    · simpa [Array.set_val_eq] using two
  rw [state]
  split_ifs <;> exact after

theorem core (decks : Player → cards.Deck) (g r : Game)
    (before : SharedExactState.Core decks g) (domain : SharedCombatResolve.Domain g)
    (effect : SharedCombatResolve.Effect g r)
    (outside : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      land p = true → AdvancedNoncombat.Outside g p.id) : SharedExactState.Core decks r :=
  ⟨⟨⟨SharedCombatCore.preserves decks g r before.toDefined effect,
    TokenOriginCombat.preserves g r effect before.origins⟩,
    stable g r effect,lands g r domain effect before.lands outside⟩,
    SharedExactCombat.preserves decks g r before.exactBudget effect⟩

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (before : SharedExactState.Core decks g) (typed : SharedBoardTypeFrames.Valid g)
    (domain : SharedCombatResolve.Domain g)
    (outside : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      land p = true → AdvancedNoncombat.Outside g p.id) :
    Game.resolve_damage_step g ⦃ r => SharedExactState.Core decks r ∧ SharedBoardTypeFrames.Valid r ⦄ := by
  apply WP.spec_mono (SharedCombatResolve.resolve g domain)
  exact fun r effect => ⟨core decks g r before domain effect outside,
    SharedBoardTypeCombat.preserves g r effect typed⟩

#print axioms core
#print axioms resolves
#print axioms stable
#print axioms seat_zero
#print axioms lands
end SharedCombatStability
