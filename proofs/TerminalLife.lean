import Composition
import CombatResolution

open Aeneas Aeneas.Std mtg_engine
namespace TerminalLife

/-- Saturation represents nonpositive terminal totals. Lifelink is credited in
    the simultaneous event ledger before the lethal-life test. -/
def project (life : Int) : Nat := life.toNat

theorem subtraction (life damage : Nat) : project ((life : Int) - damage) = life - damage := by
  simp [project]

theorem terminal (life damage : Nat) : life - damage = 0 ↔ (life : Int) - damage ≤ 0 := by omega

theorem live_exact (life damage : Nat) (h : 0 < (life : Int) - damage) :
    ((life - damage : Nat) : Int) = (life : Int) - damage := by omega

def ledger (g : Game) := AdvancedEvents.record
  (AdvancedLedger.Ledger.mk (List.replicate 240 0) (List.replicate 240 false) (List.replicate 2 0) 0)
  (AdvancedAccumulate.allEvents g g.combat.length)

def signedLife (g : Game) : Int :=
  ((AdvancedResolve.seatAt g (Foundation.other g.active)).life.val : Int) +
    ((ledger g).gain[AdvancedEvents.index (Foundation.other g.active)]! : Nat) - (ledger g).face

def Step (g r : Game) : Prop :=
  r.outcome = if signedLife g ≤ 0 then some {winner := g.active,reason := .Life} else g.outcome

theorem resolution {g r} (h : CombatResolution.Effect g r) : Step g r := by
  obtain ⟨damage,activeLife,life,m0,m1,out0,out1,hd,ha,hl,hm0,hm1,hk0,hk1,rfl⟩ := h
  have hgain := congrArg AdvancedLedger.Ledger.gain hd
  have hface := congrArg AdvancedLedger.Ledger.face hd
  have hidx : AdvancedEvents.index (Foundation.other g.active) < damage.gain.val.length := by
    cases g.active <;> simp [Foundation.other,AdvancedEvents.index]
  have hg : ((damage.gain.val[AdvancedEvents.index (Foundation.other g.active)]!).val) =
      (ledger g).gain[AdvancedEvents.index (Foundation.other g.active)]! := by
    change damage.gain.val.map UScalar.val = (ledger g).gain at hgain
    rw [← hgain]
    simp [List.getElem?_eq_getElem hidx]
  have hz : life = 0#u16 ↔ life.val = 0 := by scalar_tac
  have he : life = 0#u16 ↔ signedLife g ≤ 0 := by
    rw [hz,hl,hg]
    change damage.face.val = (ledger g).face at hface
    rw [hface]
    simp only [signedLife]
    omega
  simp only [Step,he]

/-- Each resolved step performs its signed terminal check, then either ends
combat or opens its actual response window after resetting survivor allocations. -/
inductive Audited (g : Game) : Game → Prop where
  | pending : Audited g g
  | terminal (resolved) : Step g resolved → resolved.outcome ≠ none →
      Audited g (InteractionCombatAdvance.finished resolved)
  | normal (resolved pruned) : Step g resolved → resolved.outcome = none →
      AdvancedAdvance.Pruned resolved pruned →
      Audited g (InteractionCombatAdvance.opened pruned .AfterDamage)
  | early (resolved pruned) : Step g resolved → resolved.outcome = none →
      AdvancedAdvance.Pruned resolved pruned →
      Audited g (InteractionCombatAdvance.opened pruned .AfterFirstDamage)

theorem advance {g r} (h : AdvancedAdvance.Transition g r) : Audited g r := by
  cases h with
  | pending => exact .pending
  | terminal resolved hn effect over => exact .terminal resolved (resolution effect) over
  | normal resolved pruned hn effect live normal frame retained =>
    exact .normal resolved pruned (resolution effect) live ⟨frame,retained⟩
  | early resolved pruned hn effect live first frame retained =>
    exact .early resolved pruned (resolution effect) live ⟨frame,retained⟩

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Damage → g.priority_point = none → g.outcome = none → Game.advance_damage g ⦃ r => Audited g r ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy past)
  rintro g ⟨initial,hi,history,hg⟩ hp point ho
  have ready := hg ho
  apply WP.spec_mono (ActivatedAdvanceDamage.advance (ActivatedGlobal.playerDecks (OpeningRound.get decks)) g
    ready.state ho ready.allocations hp point ready.flow.snapshot)
  exact fun r hr => advance hr.1

end TerminalLife
