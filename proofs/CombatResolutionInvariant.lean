import CombatPost

open Aeneas Aeneas.Std mtg_engine

namespace CombatResolutionInvariant
open CombatSnapshot CombatResolution CombatPost CombatLandDamage

def prepare (g : Game) (combat : alloc.vec.Vec Combat) : Game :=
  {g with phase := .Damage, actor := g.active, combat}

theorem effect_valid {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block ∨ g.phase = .Damage) (ho : g.outcome = none)
    (cs : alloc.vec.Vec Combat) (hdomain : Domain (prepare g cs))
    (hexclude : ∀ player, ∀ p ∈ (seatAt g player).board.val,
      TwoDeck.land p.card.val → Excluded (prepare g cs) p.id.val)
    (r : Game) (he : Effect (prepare g cs) r) : CombatInvariant.Inv decks r := by
  rcases he with ⟨damage,f,life,m0,m1,out0,out1,hd,hf,hl,hm0,hm1,hk0,hk1,rfl⟩
  change CombatInvariant.Inv decks (finished g life out0 out1)
  have hle : life.val ≤ (seatAt g (Foundation.other g.active)).life.val := by
    change life.val = (seatAt g (Foundation.other g.active)).life.val - f.val at hl
    omega
  apply assembled_valid h hp ho life hle damage m0 m1 out0 out1 hm0 hm1 hk0 hk1
  intro player p hp hl
  rw [hd p.id.val (board_id_bound h player p hp)]
  exact hits_zero (hexclude player p hp hl) _ (by rfl)

theorem resolve_valid {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block ∨ g.phase = .Damage) (ho : g.outcome = none)
    (cs : alloc.vec.Vec Combat) (hdomain : Domain (prepare g cs))
    (hexclude : ∀ player, ∀ p ∈ (seatAt g player).board.val,
      TwoDeck.land p.card.val → Excluded (prepare g cs) p.id.val)
    (hn : CombatPending.Next (prepare g cs) none) :
    Game.advance_damage (prepare g cs) ⦃ r => CombatInvariant.Inv decks r ⦄ := by
  apply WP.spec_mono (resolve (prepare g cs) hdomain hn)
  exact effect_valid h hp ho cs hdomain hexclude

end CombatResolutionInvariant
