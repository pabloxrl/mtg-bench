import SharedLookup
import Keywords
import PermanentKeywords

open Aeneas Aeneas.Std mtg_engine
namespace SharedFlyingLegality

def allowed (board : List Permanent) (blocker : Permanent) (attacker : U8) : Bool :=
  board.any (fun a => a.id == attacker &&
    (!(SpellCharacteristics.grants (PermanentKeywords.intrinsic a) a.temporary.grants).flying ||
      (SpellCharacteristics.grants (PermanentKeywords.intrinsic blocker) blocker.temporary.grants).flying ||
      (SpellCharacteristics.grants (PermanentKeywords.intrinsic blocker) blocker.temporary.grants).reach))

structure Domain (g : Game) : Prop where
  bound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 240
  cards : ∀ a ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val, a.card.val < 60
  unique : ∀ a ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val,
    ∀ b ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val, a.id = b.id → a = b
  attackers : ∀ c ∈ g.combat.val,
    ∃ a ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val, a.id = c.attacker

@[step] theorem refines (g : Game) (d : Domain g) (blocker : Permanent)
    (hb : blocker.card.val < 60) (c : Combat) (hc : c ∈ g.combat.val) :
    Game.flying_block_legal g blocker c.attacker ⦃ r =>
      r = allowed (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val blocker c.attacker ⦄ := by
  obtain ⟨a, ha, hid⟩ := d.attackers c hc
  unfold Game.flying_block_legal
  rw [← hid]
  step with SharedLookup.permanent g g.active a d.bound ha
    (fun p hp he => d.unique p hp a ha he) as ⟨result, hresult⟩
  simp only [hresult]
  rw [PermanentKeywords.expanded_refines blocker hb,PermanentKeywords.expanded_refines a (d.cards a ha)]
  simp only [bind_ok, Keywords.block_refines, WP.spec_ok]
  apply Bool.eq_iff_iff.mpr
  simp only [allowed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Keywords.characteristics]
  constructor
  · intro h
    exact ⟨a, ha, rfl, h⟩
  · rintro ⟨p,hp,he,h⟩
    have hp' : p = a := d.unique p hp a ha he
    simpa [hp'] using h

end SharedFlyingLegality
