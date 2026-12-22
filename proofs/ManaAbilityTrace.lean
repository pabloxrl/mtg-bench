import ManaTrace

open Aeneas Aeneas.Std mtg_engine
namespace ManaAbilityTrace

abbrev Resources := ManaTrace.Resources

/-- Ability production remains visible when basic-land taps are abstracted.
    Its floating credit expires at boundaries; it is never an untapped land. -/
inductive Event where
  | spend (cost : Nat)
  | boundary
  | land
  | untap
  | produce (amount : Nat)
  deriving DecidableEq

def legacy : ManaTrace.Event → Event
  | .spend n => .spend n
  | .boundary => .boundary
  | .land => .land
  | .untap => .untap

inductive Expanded : Resources → List Event → Resources → Prop where
  | nil (s) : Expanded s [] s
  | tap {l r f es t} : Expanded ⟨l,r,f+1⟩ es t →
      Expanded ⟨l,r+1,f⟩ es t
  | spend {l r f n es t} : n ≤ f → Expanded ⟨l,r,f-n⟩ es t →
      Expanded ⟨l,r,f⟩ (.spend n :: es) t
  | boundary {l r f es t} : Expanded ⟨l,r,0⟩ es t →
      Expanded ⟨l,r,f⟩ (.boundary :: es) t
  | land {l r f es t} : Expanded ⟨l+1,r+1,f⟩ es t →
      Expanded ⟨l,r,f⟩ (.land :: es) t
  | untap {l r f es t} : Expanded ⟨l,l,0⟩ es t →
      Expanded ⟨l,r,f⟩ (.untap :: es) t
  | produce {l r f n es t} : Expanded ⟨l,r,f+n⟩ es t →
      Expanded ⟨l,r,f⟩ (.produce n :: es) t

/-- Deferred land payment retains a separate expiring floating balance.
    Spending consumes floating credit first, then activates only the shortfall. -/
inductive Collapsed : Resources → List Event → Resources → Prop where
  | nil (s) : Collapsed s [] s
  | spend {l r f n es t} : n ≤ r+f → Collapsed ⟨l,r-(n-f),f-n⟩ es t →
      Collapsed ⟨l,r,f⟩ (.spend n :: es) t
  | boundary {l r f es t} : Collapsed ⟨l,r,0⟩ es t → Collapsed ⟨l,r,f⟩ (.boundary :: es) t
  | land {l r f es t} : Collapsed ⟨l+1,r+1,f⟩ es t → Collapsed ⟨l,r,f⟩ (.land :: es) t
  | untap {l r f es t} : Collapsed ⟨l,l,0⟩ es t → Collapsed ⟨l,r,f⟩ (.untap :: es) t
  | produce {l r f n es t} : Collapsed ⟨l,r,f+n⟩ es t → Collapsed ⟨l,r,f⟩ (.produce n :: es) t

def Dominates (actual canonical : Resources) : Prop :=
  actual.lands = canonical.lands ∧ actual.ready ≤ canonical.ready ∧
    actual.ready + actual.floating ≤ canonical.ready + canonical.floating

theorem lift {s es t} (h : ManaTrace.Expanded s es t) : Expanded s (es.map legacy) t := by
  induction h with
  | nil => exact .nil _
  | tap _ ih => exact .tap ih
  | spend hn _ ih => exact .spend hn ih
  | boundary _ ih => exact .boundary ih
  | land _ ih => exact .land ih
  | untap _ ih => exact .untap ih

/-- Erasing a land tap retains an upper budget without preserving unused
    floating mana across the boundary where it expires. -/
theorem erase {s es t} (h : Expanded s es t) :
    ∀ c, Dominates s c → ∃ last, Collapsed c es last ∧ Dominates t last := by
  induction h with
  | nil s => intro c hc; exact ⟨c,.nil _,hc⟩
  | tap h ih =>
    intro c hc
    apply ih c
    dsimp [Dominates] at *
    exact ⟨hc.1,by omega,by omega⟩
  | @spend l r f n es t hn h ih =>
    rintro ⟨cl,cr,cf⟩ hc
    obtain ⟨last,run,bound⟩ := ih ⟨cl,cr-(n-cf),cf-n⟩ (by
      dsimp [Dominates] at *
      exact ⟨hc.1,by omega,by omega⟩)
    exact ⟨last,.spend (by dsimp [Dominates] at hc; omega) run,bound⟩
  | @boundary l r f es t h ih =>
    rintro ⟨cl,cr,cf⟩ hc
    obtain ⟨last,run,bound⟩ := ih ⟨cl,cr,0⟩ (by
      dsimp [Dominates] at *; exact ⟨hc.1,hc.2.1,by omega⟩)
    exact ⟨last,.boundary run,bound⟩
  | @land l r f es t h ih =>
    rintro ⟨cl,cr,cf⟩ hc
    obtain ⟨last,run,bound⟩ := ih ⟨cl+1,cr+1,cf⟩ (by
      dsimp [Dominates] at *; exact ⟨by omega,by omega,by omega⟩)
    exact ⟨last,.land run,bound⟩
  | @untap l r f es t h ih =>
    rintro ⟨cl,cr,cf⟩ hc
    obtain ⟨last,run,bound⟩ := ih ⟨cl,cl,0⟩ (by
      dsimp [Dominates] at *; exact ⟨hc.1,by omega,by omega⟩)
    exact ⟨last,.untap run,bound⟩
  | @produce l r f n es t h ih =>
    rintro ⟨cl,cr,cf⟩ hc
    obtain ⟨last,run,bound⟩ := ih ⟨cl,cr,cf+n⟩ (by
      dsimp [Dominates] at *; exact ⟨hc.1,hc.2.1,by omega⟩)
    exact ⟨last,.produce run,bound⟩

theorem activate (l r f n : Nat) (hn : n ≤ r) {es t}
    (h : Expanded ⟨l,r-n,f+n⟩ es t) : Expanded ⟨l,r,f⟩ es t := by
  induction n generalizing r f with
  | zero => simpa using h
  | succ n ih =>
      cases r with
      | zero => omega
      | succ r =>
          apply Expanded.tap
          apply ih r (f+1) (by omega)
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Each collapsed payment has an expanded realization with exactly the
    same endpoint, including any unspent ability-produced mana. -/
theorem expand {s es t} (h : Collapsed s es t) : Expanded s es t := by
  induction h with
  | nil => exact .nil _
  | @spend l r f n es t hn h ih =>
    apply activate l r f (n-f) (by omega)
    apply Expanded.spend (by omega)
    convert ih using 1 <;> congr 1 <;> omega
  | boundary _ ih => exact .boundary ih
  | land _ ih => exact .land ih
  | untap _ ih => exact .untap ih
  | produce _ ih => exact .produce ih

theorem language (s : Resources) (es : List Event) :
    (∃ t, Expanded s es t) ↔ (∃ t, Collapsed s es t) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨last,run,_⟩ := erase h s ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
    exact ⟨last,run⟩
  · rintro ⟨t,h⟩
    exact ⟨t,expand h⟩

theorem unique {s es a b} (ha : Collapsed s es a) (hb : Collapsed s es b) : a = b := by
  induction ha generalizing b with
  | nil => cases hb; rfl
  | spend hn ha ih => cases hb with | spend hn hb => exact ih hb
  | boundary ha ih => cases hb with | boundary hb => exact ih hb
  | land ha ih => cases hb with | land hb => exact ih hb
  | untap ha ih => cases hb with | untap hb => exact ih hb
  | produce ha ih => cases hb with | produce hb => exact ih hb

/-- Produced mana cannot be saved past a boundary without a land to activate. -/
theorem production_expires : ¬∃ t, Collapsed ⟨0,0,0⟩ [.produce 1,.boundary,.spend 1] t := by
  rintro ⟨t,h⟩
  cases h with
  | produce h => cases h with
    | boundary h => cases h with
      | spend impossible _ => omega

#print axioms erase
#print axioms expand
#print axioms language
#print axioms production_expires
end ManaAbilityTrace
