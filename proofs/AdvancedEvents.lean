import AdvancedLedger
import AdvancedPending

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedEvents
open AdvancedLedger AdvancedSurvivors

/-- Each event carries source characteristics from the damage-step snapshot.
    Applying events only builds a ledger: no creature is removed here. -/
inductive Event where
  | creature (controller target : Nat) (death life : Bool) (amount : Nat)
  | player (controller : Nat) (life : Bool) (amount : Nat)

def applyEvent (l : Ledger) : Event → Ledger
  | .creature p t d k n => creature l p t d k n
  | .player p k n => player l p k n

def amount : Event → Nat
  | .creature _ _ _ _ n => n
  | .player _ _ n => n

def cost (events : List Event) : Nat := (events.map amount).sum

def record (l : Ledger) (events : List Event) : Ledger := events.foldl applyEvent l

def Bounded (l : Ledger) (bound : Nat) : Prop :=
  (∀ x ∈ l.damage, x ≤ bound) ∧ (∀ x ∈ l.gain, x ≤ bound) ∧ l.face ≤ bound

theorem bounded_mono {l : Ledger} {a b : Nat} (h : Bounded l a) (hab : a ≤ b) : Bounded l b := by
  obtain ⟨hd,hg,hf⟩ := h
  exact ⟨fun x hx => Nat.le_trans (hd x hx) hab, fun x hx => Nat.le_trans (hg x hx) hab, Nat.le_trans hf hab⟩

theorem get_bound {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) (i : Nat) : xs[i]! ≤ b := by
  by_cases hi : i < xs.length
  · simpa [getElem!_pos, hi] using h xs[i] (List.getElem_mem hi)
  · simp [getElem!_neg, hi]

theorem set_bound {xs : List Nat} {b v : Nat} (h : ∀ x ∈ xs, x ≤ b) (hv : v ≤ b) (i : Nat) :
    ∀ x ∈ xs.set i v, x ≤ b := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | hx
  · exact h x hx
  · simpa [hx] using hv

theorem event_bound (l : Ledger) (e : Event) (b : Nat) (h : Bounded l b) :
    Bounded (applyEvent l e) (b + amount e) := by
  obtain ⟨hd,hg,hf⟩ := h
  cases e with
  | creature p t d k n =>
    change Bounded (creature l p t d k n) (b + n)
    have ht := get_bound hd t
    have hp := get_bound hg p
    refine ⟨set_bound (fun x hx => by have := hd x hx; omega) (by cases k <;> simp_all <;> omega) t,
      set_bound (fun x hx => by have := hg x hx; omega) (by cases k <;> simp_all <;> omega) p, ?_⟩
    exact Nat.le_trans hf (Nat.le_add_right b n)
  | player p k n =>
    change Bounded (player l p k n) (b + n)
    have hp := get_bound hg p
    refine ⟨fun x hx => by have := hd x hx; exact Nat.le_trans this (Nat.le_add_right b n),
      set_bound (fun x hx => by have := hg x hx; omega) (by cases k <;> simp_all <;> omega) p, ?_⟩
    exact Nat.add_le_add_right hf n

theorem record_bound (l : Ledger) (events : List Event) (b : Nat) (h : Bounded l b) :
    Bounded (record l events) (b + cost events) := by
  induction events generalizing l b with
  | nil => simpa [record, cost] using h
  | cons e es ih =>
    have hr := ih (applyEvent l e) (b + amount e) (event_bound l e b h)
    simpa [record, cost, List.foldl_cons, Nat.add_assoc] using hr

def index : mtg_engine.Player → Nat | .One => 0 | .Two => 1

/-- Missing blockers contribute no damage. This also handles pruning after the early step. -/
def blockerEvents (g : Game) (c : Combat) (attacker : Permanent) (j : Nat) : List Event :=
  match (board g (Foundation.other g.active)).val.find? (fun p => p.id == c.blockers.val[j]!) with
  | none => []
  | some blocker =>
    (if AdvancedParticipation.eligible g attacker then
      [.creature (index g.active) blocker.id.val
        (TwoDeck.deathtouch attacker.card.val || attacker.temporary.grants.deathtouch) (TwoDeck.lifelink attacker.card.val || attacker.temporary.grants.lifelink) (c.assigned.val[j]!).val]
     else []) ++
    (if AdvancedParticipation.eligible g blocker then
      [.creature (index (Foundation.other g.active)) attacker.id.val
        (TwoDeck.deathtouch blocker.card.val || blocker.temporary.grants.deathtouch) (TwoDeck.lifelink blocker.card.val || blocker.temporary.grants.lifelink) (((TwoDeck.power blocker.card.val : Int) + blocker.temporary.power.val).toNat)]
     else [])

@[step] theorem creature_checked (l : DamageLedger) (controller : Usize) (target : U8)
    (source : keywords.Keywords) (n : U16) (b : Nat)
    (hc : controller.val < 2) (ht : target.val < 80)
    (hb : Bounded (abstract l) b) (hs : b + n.val ≤ 65535) :
    DamageLedger.creature l controller target source n ⦃ r =>
      abstract r = creature (abstract l) controller.val target.val source.deathtouch source.lifelink n.val ∧
      Bounded (abstract r) (b + n.val) ⦄ := by
  have hd := get_bound hb.1 target.val
  have hg := get_bound hb.2.1 controller.val
  have hdl : target.val < l.damage.val.length := by
    rw [Array.property]; scalar_tac
  have hgl : controller.val < l.gain.val.length := by simpa using hc
  have hd' : (l.damage.val[target.val]!).val ≤ b := by
    simpa [abstract, List.getElem?_eq_getElem hdl] using hd
  have hg' : (l.gain.val[controller.val]!).val ≤ b := by
    simpa [abstract, List.getElem?_eq_getElem hgl] using hg
  step with creature_refines l controller target source n hc (by omega) (by omega)
    (by cases source.lifelink <;> simp_all <;> omega) as ⟨r, hr⟩
  refine ⟨hr, ?_⟩
  rw [hr]
  exact event_bound (abstract l) (.creature controller.val target.val source.deathtouch source.lifelink n.val) b hb

@[step] theorem player_checked (l : DamageLedger) (controller : Usize)
    (source : keywords.Keywords) (n : U16) (b : Nat)
    (hc : controller.val < 2) (hb : Bounded (abstract l) b) (hs : b + n.val ≤ 65535) :
    DamageLedger.player l controller source n ⦃ r =>
      abstract r = player (abstract l) controller.val source.lifelink n.val ∧
      Bounded (abstract r) (b + n.val) ⦄ := by
  have hg := get_bound hb.2.1 controller.val
  have hgl : controller.val < l.gain.val.length := by simpa using hc
  have hg' : (l.gain.val[controller.val]!).val ≤ b := by
    simpa [abstract, List.getElem?_eq_getElem hgl] using hg
  have hf : l.face.val ≤ b := hb.2.2
  step with player_refines l controller source n hc (by omega)
    (by cases source.lifelink <;> simp_all <;> omega) as ⟨r, hr⟩
  refine ⟨hr, ?_⟩
  rw [hr]
  exact event_bound (abstract l) (.player controller.val source.lifelink n.val) b hb

end AdvancedEvents
