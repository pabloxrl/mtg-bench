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
  (AdvancedLedger.Ledger.mk (List.replicate 80 0) (List.replicate 80 false) (List.replicate 2 0) 0)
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

/-- Each resolved step has its own signed terminal check. A terminal early step
    ends combat; survivors proceed to normal-step choices or resolution. -/
inductive Audited (g : Game) : Game → Prop where
  | pending : Audited g g
  | normal (first) : Step g first → Audited g (AdvancedClock.finish first)
  | early_terminal (first) : Step g first → first.outcome ≠ none → Audited g (AdvancedClock.finish first)
  | early_pending (first second) : Step g first → first.outcome = none →
      AdvancedAdvance.Pruned first second → Audited g second
  | early_normal (first second last) : Step g first → first.outcome = none →
      AdvancedAdvance.Pruned first second → Step second last → Audited g (AdvancedClock.finish last)

theorem advance {g r} (h : AdvancedAdvance.Transition g r) : Audited g r := by
  cases h with
  | pending => exact .pending
  | normal first _ _ he => exact .normal first (resolution he)
  | early_terminal first _ _ he ho => exact .early_terminal first (resolution he) ho
  | early_pending first second _ _ _ he ho hr _ => exact .early_pending first _ (resolution he) ho hr
  | early_normal first second last _ _ he ho hr _ hl => exact .early_normal first second last (resolution he) ho hr (resolution hl)

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Damage → g.outcome = none → Game.advance_damage g ⦃ r => Audited g r ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks past)
  rintro g ⟨initial,hi,history,hg⟩ hp ho
  apply WP.spec_mono (AdvancedAdvance.advance g (AdvancedGameDomain.domain hg.state.toInv hp))
  exact fun r hr => advance hr.1

end TerminalLife
