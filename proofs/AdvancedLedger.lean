import AdvancedKeywords

open Aeneas Aeneas.Std mtg_engine

namespace AdvancedLedger
set_option maxRecDepth 2048

/-- Independent simultaneous damage accounting, before state-based actions. -/
structure Ledger where
  damage : List Nat
  deathtouch : List Bool
  gain : List Nat
  face : Nat
  deriving DecidableEq

def abstract (l : DamageLedger) : Ledger :=
  ⟨l.damage.val.map UScalar.val, l.deathtouch.val,
    l.gain.val.map UScalar.val, l.face.val⟩

def creature (l : Ledger) (controller target : Nat) (death life : Bool) (n : Nat) : Ledger :=
  { l with damage := l.damage.set target (l.damage[target]! + n)
           deathtouch := if death && decide (0 < n) then l.deathtouch.set target true else l.deathtouch
           gain := l.gain.set controller (l.gain[controller]! + if life then n else 0) }

def player (l : Ledger) (controller : Nat) (life : Bool) (n : Nat) : Ledger :=
  { l with face := l.face + n
           gain := l.gain.set controller (l.gain[controller]! + if life then n else 0) }

@[step] theorem new_refines : DamageLedger.new ⦃ r =>
    abstract r = ⟨List.replicate 240 0, List.replicate 240 false, List.replicate 2 0, 0⟩ ⦄ := by
  simp [DamageLedger.new, abstract, Array.repeat]

@[step] theorem player_refines (l : DamageLedger) (controller : Usize)
    (source : keywords.Keywords) (n : U16) (hc : controller.val < 2)
    (hf : l.face.val + n.val ≤ 65535)
    (hg : (l.gain.val[controller.val]!).val + (if source.lifelink then n.val else 0) ≤ 65535) :
    DamageLedger.player l controller source n ⦃ r =>
      abstract r = player (abstract l) controller.val source.lifelink n.val ⦄ := by
  unfold DamageLedger.player
  step as ⟨face, hface⟩
  simp only [AdvancedKeywords.lifelink_refines, bind_ok]
  step as ⟨gain, hgain⟩
  have hlen : controller.val < l.gain.val.length := by simpa using hc
  have hgainval : gain.val = (l.gain.val[controller.val]!).val := by simp [hgain, List.getElem?_eq_getElem hlen]
  have hamount : (if source.lifelink then n else 0#u16).val = (if source.lifelink then n.val else 0) := by cases source.lifelink <;> rfl
  step as ⟨sum, hsum⟩
  step as ⟨gains, hgains⟩
  simp [abstract, player, hgains, List.map_set, hface, hsum, hgainval, hamount, List.getElem?_eq_getElem hlen]

@[step] theorem creature_refines (l : DamageLedger) (controller : Usize) (target : U8)
    (source : keywords.Keywords) (n : U16) (hc : controller.val < 2) (ht : target.val < 240)
    (hd : (l.damage.val[target.val]!).val + n.val ≤ 65535)
    (hg : (l.gain.val[controller.val]!).val + (if source.lifelink then n.val else 0) ≤ 65535) :
    DamageLedger.creature l controller target source n ⦃ r =>
      abstract r = creature (abstract l) controller.val target.val source.deathtouch source.lifelink n.val ⦄ := by
  unfold DamageLedger.creature
  step with UScalar.cast_inBounds_spec as ⟨idx, hidx⟩
  step as ⟨damage, hdamage⟩
  have hlen : target.val < l.damage.val.length := by simpa using ht
  have hdamageval : damage.val = (l.damage.val[target.val]!).val := by simp [hdamage, hidx, List.getElem?_eq_getElem hlen]
  step as ⟨sum, hsum⟩
  step as ⟨damages, hdamages⟩
  simp only [AdvancedKeywords.deathtouch_refines, bind_ok]
  by_cases hit : (source.deathtouch && decide (0 < n.val)) = true
  · simp only [hit, ↓reduceIte]
    step with UScalar.cast_inBounds_spec as ⟨idx2, hidx2⟩
    step as ⟨deaths, hdeaths⟩
    simp only [AdvancedKeywords.lifelink_refines, bind_ok]
    step as ⟨gain, hgain⟩
    have hgl : controller.val < l.gain.val.length := by simpa using hc
    have hgainval : gain.val = (l.gain.val[controller.val]!).val := by simp [hgain, List.getElem?_eq_getElem hgl]
    have hamount : (if source.lifelink then n else 0#u16).val = (if source.lifelink then n.val else 0) := by cases source.lifelink <;> rfl
    step as ⟨gainSum, hgainSum⟩
    step as ⟨gains, hgains⟩
    simp [abstract, creature, hdamages, hdeaths, hgains, List.map_set, hidx, hidx2,
      hsum, hdamageval, hgainSum, hgainval, hamount, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hgl, hit]
  · have hfalse : (source.deathtouch && decide (0 < n.val)) = false := Bool.eq_false_iff.mpr hit
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, bind_ok]
    simp only [AdvancedKeywords.lifelink_refines, bind_ok]
    step as ⟨gain, hgain⟩
    have hgl : controller.val < l.gain.val.length := by simpa using hc
    have hgainval : gain.val = (l.gain.val[controller.val]!).val := by simp [hgain, List.getElem?_eq_getElem hgl]
    have hamount : (if source.lifelink then n else 0#u16).val = (if source.lifelink then n.val else 0) := by cases source.lifelink <;> rfl
    step as ⟨gainSum, hgainSum⟩
    step as ⟨gains, hgains⟩
    simp [abstract, creature, hdamages, hgains, List.map_set, hidx,
      hsum, hdamageval, hgainSum, hgainval, hamount, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hgl, hit]

end AdvancedLedger
