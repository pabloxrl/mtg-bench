import ManaChoices
import InteractionManaMenu

open Aeneas Aeneas.Std mtg_engine
namespace ManaColorResources
noncomputable section

/-- Available sources are retained separately by immutable mana color. -/
def count (board : List Permanent) (color : cards.Color) : Nat :=
  (board.filter (Mana.matching color)).length

def total (board : List Permanent) : Nat := (board.filter Mana.available).length

def Equivalent (a b : List Permanent) : Prop :=
  total a = total b ∧ ∀ color, count a color = count b color

theorem scan_prefix (board : List Permanent) (accept : Permanent → Bool) (n : Nat)
    (hn : n ≤ board.length) :
    (Mana.scanned (fun i => (board[i]?).any accept) n).length =
      ((board.take n).filter accept).length := by
  induction n with
  | zero => simp [Mana.scanned]
  | succ n ih =>
    have hi : n < board.length := by omega
    rw [Mana.scanned_succ,List.take_succ_eq_append_getElem hi,List.filter_append,
      List.length_append,List.length_append,ih (by omega)]
    simp only [List.getElem?_eq_getElem hi,Option.any_some]
    cases flag : accept board[n] <;> simp [flag]

theorem count_scanned (board : List Permanent) (color : cards.Color) :
    count board color = (Mana.scanned (Mana.matchingAt board color) board.length).length := by
  unfold count Mana.matchingAt
  simpa using (scan_prefix board (Mana.matching color) board.length (by omega)).symm

theorem total_scanned (board : List Permanent) :
    total board = (Mana.scanned (Mana.availableAt board) board.length).length := by
  unfold total Mana.availableAt
  simpa using (scan_prefix board Mana.available board.length (by omega)).symm

/-- Colored availability and total capacity jointly characterize the actual
    legacy selector. Equal total resources alone is insufficient. -/
theorem payable {a b} (h : Equivalent a b) (card : cards.Card) :
    Mana.Payable a card ↔ Mana.Payable b card := by
  unfold Mana.Payable
  rw [← count_scanned,← count_scanned,← total_scanned,← total_scanned,h.1,h.2]

@[simp] theorem count_cons (p : Permanent) (ps : List Permanent) (color : cards.Color) :
    count (p::ps) color = (if Mana.matching color p then 1 else 0) + count ps color := by
  simp [count,List.filter_cons]
  split <;> simp_all [Nat.add_comm]

@[simp] theorem count_append (a b : List Permanent) (color : cards.Color) :
    count (a ++ b) color = count a color + count b color := by
  simp [count,List.filter_append]

/-- The selected source's color can be recovered from positive availability,
    supplying a real witness for corresponding explicit activations. -/
theorem witness {board color} (positive : 0 < count board color) :
    ∃ p ∈ board, Mana.available p = true ∧ (Mana.facts p.card).color = color := by
  obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp positive
  have member := List.mem_filter.mp hp
  exact ⟨p,member.1,by simpa [Mana.matching] using member.2⟩

/-- On the original monochrome decks the colored relation reduces to the
    established scalar budget relation, preserving that comparison boundary. -/
theorem count_mono {board color} (mono : ManaChoices.Monocolor board color) (query : cards.Color) :
    count board query = if query = color then total board else 0 := by
  by_cases same : query = color
  · subst query
    rw [if_pos rfl,count_scanned,total_scanned,
      funext (ManaChoices.matching_mono board color mono)]
  · rw [if_neg same]
    unfold count
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    intro matching
    have flags : Mana.available p = true ∧ (Mana.facts p.card).color = query := by
      simpa [Mana.matching] using matching
    have land : p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37 := by
      have both : p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37) := by
        simpa [Mana.available,or_assoc] using (Bool.and_eq_true_iff.mp flags.1).1
      exact both.2
    exact same (flags.2.symm.trans (mono p hp land))

theorem monochrome {a b color} (same : total a = total b)
    (left : ManaChoices.Monocolor a color) (right : ManaChoices.Monocolor b color) : Equivalent a b := by
  refine ⟨same,?_⟩
  intro query
  rw [count_mono left,count_mono right,same]

/-- Filtering available source colors respects each coordinate independently. -/
theorem selected_count (board : List Permanent) (select : cards.Color → Bool) :
    (board.filter (fun p => Mana.available p && select (Mana.facts p.card).color)).length =
      (if select .Green then count board .Green else 0) +
      (if select .White then count board .White else 0) +
      (if select .Red then count board .Red else 0) +
      (if select .Blue then count board .Blue else 0) := by
  induction board with
  | nil => simp [count]
  | cons p ps ih =>
    simp only [List.filter_cons,count_cons]
    cases color : (Mana.facts p.card).color <;> cases available : Mana.available p <;>
      simp [Mana.matching,color,available,ih]
    all_goals split_ifs <;> simp_all [List.length_cons,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem selected_equal {a b} (h : Equivalent a b) (select : cards.Color → Bool) :
    (a.filter (fun p => Mana.available p && select (Mana.facts p.card).color)).length =
      (b.filter (fun p => Mana.available p && select (Mana.facts p.card).color)).length := by
  rw [selected_count,selected_count]
  simp only [h.2]

def colorKind : cards.Color → Usize
  | .White => 0#usize | .Blue => 1#usize | .Red => 3#usize | .Green => 4#usize

def room (pool : interaction.ManaPool) (color : cards.Color) : Bool :=
  decide ((InteractionMana.amounts pool)[(colorKind color).val]! < 65535)

theorem available_iff (pool : interaction.ManaPool) (p : Permanent) :
    InteractionManaMenu.available pool p ↔
      (Mana.available p && room pool (Mana.facts p.card).color) = true := by
  cases color : (Mana.facts p.card).color <;>
    simp [InteractionManaMenu.available,Mana.available,room,InteractionManaMenu.kind,
      colorKind,color,Bool.and_eq_true,and_assoc,or_assoc]

/-- Actual activation menus retain every available source occurrence, including
    color-specific pool capacity checks. -/
theorem menu_count (pool : interaction.ManaPool) (board : List Permanent) :
    (InteractionManaMenu.menu pool board).length =
      (board.filter (fun p => Mana.available p && room pool (Mana.facts p.card).color)).length := by
  induction board with
  | nil => rfl
  | cons p ps ih =>
    simp only [InteractionManaMenu.menu,List.flatMap_cons,List.length_append,List.filter_cons]
    simp only [InteractionManaMenu.menu,List.length_flatMap] at ih
    by_cases offered : InteractionManaMenu.available pool p
    · have yes := (available_iff pool p).mp offered
      simp [offered,yes,ih,Nat.add_comm]
    · have no : (Mana.available p && room pool (Mana.facts p.card).color) ≠ true :=
        fun yes => offered ((available_iff pool p).mpr yes)
      simp [offered,no,ih]

theorem menus_equal {a b} (h : Equivalent a b) (pool : interaction.ManaPool) :
    (InteractionManaMenu.menu pool a).length = (InteractionManaMenu.menu pool b).length := by
  rw [menu_count,menu_count]
  exact selected_equal h (room pool)

/-- Replacing one physical source changes a filtered resource count by exactly
    its old and new contribution. -/
theorem filter_set (board : List Permanent) (accept : Permanent → Bool) (i : Nat)
    (old fresh : Permanent) (selected : board[i]? = some old) :
    ((board.set i fresh).filter accept).length + (if accept old then 1 else 0) =
      (board.filter accept).length + (if accept fresh then 1 else 0) := by
  induction board generalizing i with
  | nil => simp at selected
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at selected
      subst p
      cases before : accept old <;> cases after : accept fresh <;>
        simp [List.filter_cons,before,after,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    | succ i =>
      simp only [List.getElem?_cons_succ] at selected
      have tail := ih i selected
      cases flag : accept p <;> simp [List.filter_cons,flag] <;> omega

theorem tapped_count (board : List Permanent) (i : Nat) (p : Permanent)
    (selected : board[i]? = some p) (color : cards.Color) :
    count (Deployment.tapped board [i]) color + (if Mana.matching color p then 1 else 0) = count board color := by
  obtain ⟨hi,he⟩ := List.getElem_of_getElem? selected
  have changed := Deployment.tapped_push board [] i hi
  simp only [Deployment.tapped_nil,List.nil_append] at changed
  rw [← changed,he]
  simpa [count,Mana.matching,Mana.available] using
    filter_set board (Mana.matching color) i p {p with tapped := true} selected

theorem tapped_total (board : List Permanent) (i : Nat) (p : Permanent)
    (selected : board[i]? = some p) :
    total (Deployment.tapped board [i]) + (if Mana.available p then 1 else 0) = total board := by
  obtain ⟨hi,he⟩ := List.getElem_of_getElem? selected
  have changed := Deployment.tapped_push board [] i hi
  simp only [Deployment.tapped_nil,List.nil_append] at changed
  rw [← changed,he]
  simpa [total,Mana.available] using
    filter_set board Mana.available i p {p with tapped := true} selected

/-- Corresponding activations consume the same color. Unlike the scalar
    relation, this preserves future colored payments on mixed-color boards. -/
theorem activation {a b i j p q} (same : Equivalent a b)
    (left : a[i]? = some p) (right : b[j]? = some q)
    (availableLeft : Mana.available p = true) (availableRight : Mana.available q = true)
    (color : (Mana.facts p.card).color = (Mana.facts q.card).color) :
    Equivalent (Deployment.tapped a [i]) (Deployment.tapped b [j]) := by
  constructor
  · have one := tapped_total a i p left
    have two := tapped_total b j q right
    simp only [availableLeft,availableRight,ite_true] at one two
    have before := same.1
    omega
  · intro query
    have one := tapped_count a i p left query
    have two := tapped_count b j q right query
    have delta : Mana.matching query p = Mana.matching query q := by
      simp only [Mana.matching,availableLeft,availableRight,color]
    rw [delta] at one
    have before := same.2 query
    omega

end
end ManaColorResources
