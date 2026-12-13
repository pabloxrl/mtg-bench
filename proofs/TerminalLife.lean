import Composition

open Aeneas Aeneas.Std mtg_engine
namespace TerminalLife

/-- Signed rules life and the API's saturating representation agree until the
first lethal event. Zero represents every nonpositive terminal life total. -/
def project (life : Int) : Nat := life.toNat

theorem subtraction (life damage : Nat) :
    project ((life : Int) - damage) = life - damage := by
  simp [project]

theorem terminal (life damage : Nat) :
    life - damage = 0 ↔ (life : Int) - damage ≤ 0 := by omega

theorem live_exact (life damage : Nat) (h : 0 < (life : Int) - damage) :
    ((life - damage : Nat) : Int) = (life : Int) - damage := by omega

/-- Resolution uses exactly the signed-life terminal test. Remaining zones and
damage are already described by CombatResolution.Effect; no signed total is
observable after the terminal transition in this restricted API. -/
theorem resolution {g r} (h : CombatResolution.Effect g r) :
    r.outcome = if ((CombatSnapshot.seatAt g (Foundation.other g.active)).life.val : Int) -
      CombatAccumulate.face g g.combat.length ≤ 0
      then some { winner := g.active, reason := .Life } else g.outcome := by
  obtain ⟨damage,f,life,m0,m1,out0,out1,hd,hf,hl,hm0,hm1,hk0,hk1,rfl⟩ := h
  have he : life = 0#u16 ↔
      ((CombatSnapshot.seatAt g (Foundation.other g.active)).life.val : Int) -
      CombatAccumulate.face g g.combat.length ≤ 0 := by
    have hz : life = 0#u16 ↔ life.val = 0 := by scalar_tac
    rw [hz]
    rw [hl,hf]
    exact terminal _ _
  simp only [he]

/-- Initialization and the entire prior history supply resolution safety. The
only remaining premise selects a completed damage decision, not an invariant. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      CombatPending.Next g none → Game.advance_damage g ⦃ r =>
        r.outcome = if ((CombatSnapshot.seatAt g (Foundation.other g.active)).life.val : Int) -
          CombatAccumulate.face g g.combat.length ≤ 0
          then some { winner := g.active, reason := .Life } else g.outcome ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks past)
  rintro g ⟨initial,hi,history,hg⟩ hn
  apply WP.spec_mono (CombatResolution.resolve g (CombatSnapshot.domain hg.state.toInv) hn)
  exact fun r hr => resolution hr

end TerminalLife
