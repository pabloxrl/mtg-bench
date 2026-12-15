import CombatAccumulate
import AdvancedResolve

open Aeneas Aeneas.Std mtg_engine
namespace CombatResolution

/-- The shared per-step specification includes both life credits and the
    deathtouch ledger. Combat phase advancement is specified separately. -/
abbrev Marked := AdvancedResolve.Marked
abbrev Killed := AdvancedResolve.Killed
abbrev hurtSeats := AdvancedResolve.hurtSeats
abbrev Effect := AdvancedResolve.Effect

theorem hurt_properties (g : Game) (activeLife defenderLife : U16) (p : Player) :
    let s := TwoDeck.atPlayer (hurtSeats g activeLife defenderLife) (TwoDeck.player p)
    s.board = (AdvancedResolve.seatAt g p).board ∧
      s.graveyard = (AdvancedResolve.seatAt g p).graveyard :=
  AdvancedResolve.hurt_properties g activeLife defenderLife p

@[step] theorem resolve (g : Game) (h : AdvancedResolve.Domain g) :
    Game.resolve_damage_step g ⦃ r => Effect g r ⦄ :=
  AdvancedResolve.resolve g h

end CombatResolution
