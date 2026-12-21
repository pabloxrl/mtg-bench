import AdvancedDeaths
import AdvancedTrample
import CombatMark
import AdvancedLedger

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedStateBased

/-- State-based lethality uses accumulated damage and the deathtouch ledger.
    Life loss has no entry in either ledger. -/
def dead (deaths : List Bool) (p : TwoDeck.Permanent) : Bool :=
  !(p.card == 0 || p.card == 7 || p.card == 19 || p.card == 37) &&
    (decide (((TwoDeck.toughness p.card : Int) + p.temporaryToughness).toNat ≤ p.damage) || deaths[p.id]!)

def clear (deaths : List Bool) (s : TwoDeck.Seat) : TwoDeck.Seat :=
  { s with graveyard := s.graveyard ++ ((s.board.filter (dead deaths)).map (·.card))
           board := s.board.filter (fun p => !(dead deaths p)) }

def mark (damage : List Nat) (s : TwoDeck.Seat) : TwoDeck.Seat :=
  { s with board := s.board.map (fun p => {p with damage := p.damage + damage[p.id]!}) }

theorem dead_refines (dt : Array Bool 80#usize) (p : Permanent) (hc : p.card.val < 46) :
    AdvancedDeaths.dead dt p = dead dt.val (TwoDeck.permanent p) := by
  simp [AdvancedDeaths.dead, dead, TwoDeck.permanent, AdvancedTrample.toughness_facts p.card hc]

theorem survivors_abstract (dt : Array Bool 80#usize) (ps : List Permanent)
    (hc : ∀ p ∈ ps, p.card.val < 46) :
    (AdvancedDeaths.survivors dt ps).map TwoDeck.permanent =
      (ps.map TwoDeck.permanent).filter (fun p => !(dead dt.val p)) := by
  induction ps with
  | nil => simp [AdvancedDeaths.survivors]
  | cons p ps ih =>
    have hp := dead_refines dt p (hc p (by simp))
    have hi := ih (fun q hq => hc q (by simp [hq]))
    cases hd : AdvancedDeaths.dead dt p <;>
      simp_all [AdvancedDeaths.survivors]

theorem deaths_abstract (dt : Array Bool 80#usize) (ps : List Permanent)
    (hc : ∀ p ∈ ps, p.card.val < 46) :
    (AdvancedDeaths.deaths dt ps).map UScalar.val =
      (((ps.map TwoDeck.permanent).filter (dead dt.val)).map (·.card)) := by
  induction ps with
  | nil => simp [AdvancedDeaths.deaths]
  | cons p ps ih =>
    have hp := dead_refines dt p (hc p (by simp))
    have hi := ih (fun q hq => hc q (by simp [hq]))
    cases hd : AdvancedDeaths.dead dt p <;>
      simp_all [AdvancedDeaths.deaths, TwoDeck.permanent]

@[step] theorem remove_abstract (s : Seat) (dt : Array Bool 80#usize)
    (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 46) (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      (Mana.facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767) :
    Seat.remove_lethal s dt ⦃ r => TwoDeck.seat r = clear dt.val (TwoDeck.seat s) ⦄ := by
  step with AdvancedDeaths.remove_checked s dt hb hg hc hi ht as ⟨r,hl,hh,hlib,hgrave,hboard⟩
  simp [TwoDeck.seat, clear, hl, hh, hlib, hgrave, hboard,
    survivors_abstract dt s.board.val hc, deaths_abstract dt s.board.val hc]

theorem mark_abstract (s r : Seat) (damage : Array U16 80#usize)
    (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (hl : r.life = s.life) (hh : r.hand = s.hand) (hlib : r.library = s.library)
    (hg : r.graveyard = s.graveyard)
    (hb : r.board.val.map TwoDeck.permanent = s.board.val.map (CombatMark.marked damage)) :
    TwoDeck.seat r = mark (damage.val.map UScalar.val) (TwoDeck.seat s) := by
  simp only [TwoDeck.seat, mark, hl, hh, hlib, hg, hb, List.map_map, TwoDeck.Seat.mk.injEq,
    true_and]
  apply List.map_congr_left
  intro p hp
  have hid : p.id.val < damage.val.length := by simpa using hi p hp
  simp [CombatMark.marked, CombatMark.amount, TwoDeck.permanent, List.getElem?_eq_getElem hid]

/-- The actual marking and removal methods compose; intermediate board contents
    still include all creatures that dealt simultaneous damage. -/
@[step] theorem mark_then_remove (s : Seat) (damage : Array U16 80#usize) (dt : Array Bool 80#usize)
    (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 46) (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (hs : ∀ p ∈ s.board.val, p.damage.val + CombatMark.amount damage p.id.val ≤ 65535)
    (ht : ∀ p ∈ s.board.val,
      (Mana.facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767) :
    (do let marked ← Seat.mark_damage s damage; Seat.remove_lethal marked dt) ⦃ r =>
      TwoDeck.seat r = clear dt.val (mark (damage.val.map UScalar.val) (TwoDeck.seat s)) ⦄ := by
  step with CombatMark.mark_checked s damage hb hi hs as ⟨marked,hl,hh,hlib,hgrave,hboard⟩
  have horigin : ∀ p ∈ marked.board.val, ∃ q ∈ s.board.val,
      TwoDeck.permanent p = CombatMark.marked damage q := by
    intro p hp
    have hm : TwoDeck.permanent p ∈ s.board.val.map (CombatMark.marked damage) := by
      rw [← hboard]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
    exact ⟨q,hq,he.symm⟩
  have hmb : marked.board.length ≤ 40 := by
    have he := congrArg List.length hboard
    simp only [List.length_map] at he
    change marked.board.val.length ≤ 40
    change s.board.val.length ≤ 40 at hb
    omega
  have hmc : ∀ p ∈ marked.board.val, p.card.val < 46 := by
    intro p hp
    obtain ⟨q,hq,he⟩ := horigin p hp
    have hec := congrArg TwoDeck.Permanent.card he
    change p.card.val = q.card.val at hec
    simpa [hec] using hc q hq
  have hmi : ∀ p ∈ marked.board.val, p.id.val < 80 := by
    intro p hp
    obtain ⟨q,hq,he⟩ := horigin p hp
    have hei := congrArg TwoDeck.Permanent.id he
    change p.id.val = q.id.val at hei
    simpa [hei] using hi q hq
  have hmt : ∀ p ∈ marked.board.val,
      (Mana.facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767 := by
    intro p hp
    obtain ⟨q,hq,he⟩ := horigin p hp
    have hec := congrArg TwoDeck.Permanent.card he
    have het := congrArg TwoDeck.Permanent.temporaryToughness he
    change p.card.val = q.card.val at hec
    change p.temporary.toughness.val = q.temporary.toughness.val at het
    have hcard : p.card = q.card := UScalar.eq_of_val_eq hec
    simpa [hcard, het] using ht q hq
  step with remove_abstract marked dt hmb (by simpa [hgrave] using hg) hmc hmi hmt as ⟨r,hr⟩
  rw [hr, mark_abstract s marked damage hi hl hh hlib hgrave hboard]

end AdvancedStateBased
