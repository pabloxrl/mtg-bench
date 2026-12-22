import ActivatedAllocationFinish

open Aeneas Aeneas.Std mtg_engine
noncomputable section
namespace ActivatedAllocationPlan
open AdvancedAllocationTargets ActivatedGlobal

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A witness that every fresh valid boundary admits a plan: each eligible
    blocked attacker assigns its power to its first remaining blocker. -/
noncomputable def canonical (g : Game) (attacker : U8) (target : Option U8) : Nat := by
  classical
  exact match target with
  | none => 0
  | some blocker => if ∃ c ∈ g.combat.val, c.attacker = attacker ∧ Needs g c ∧
      c.blockers.val.head? = some blocker then CombatPending.attackPower g attacker else 0

theorem canonical_value {decks g} (h : ActivatedGlobal.Live decks g)
    (c : Combat) (hc : c ∈ g.combat.val) (b : U8) :
    canonical g c.attacker (some b) = if Needs g c ∧ c.blockers.val.head? = some b
      then CombatPending.attackPower g c.attacker else 0 := by
  classical
  have he : (∃ d ∈ g.combat.val, d.attacker = c.attacker ∧ Needs g d ∧ d.blockers.val.head? = some b) ↔
      Needs g c ∧ c.blockers.val.head? = some b := by
    constructor
    · rintro ⟨d,hd,ha,hn,hb⟩
      have hdc := ActivatedAssignmentDomain.unique g h.state.live.combat.combat d c hd hc ha
      simpa [hdc] using And.intro hn hb
    · intro hn; exact ⟨c,hc,rfl,hn⟩
  simp only [canonical,he]

theorem canonical_power {decks g} (h : ActivatedGlobal.Live decks g)
    (c : Combat) (hc : c ∈ g.combat.val) (hn : Needs g c) :
    (amounts (canonical g) c).sum = CombatPending.attackPower g c.attacker := by
  classical
  have hnd := blockers_nodup g h.state.live.combat.combat c hc
  cases hs : c.blockers.val with
  | nil => exact False.elim (hn.1 hs)
  | cons b bs =>
    have hb : b ∉ bs := by simpa [hs] using (List.nodup_cons.mp (hs ▸ hnd)).1
    have hz : bs.map (fun d => canonical g c.attacker (some d)) = bs.map (fun _ => 0) := by
      apply List.map_congr_left
      intro d hd
      rw [canonical_value h c hc d]
      have hne : b ≠ d := by intro he; exact hb (he.symm ▸ hd)
      simp [hn,hs,hne]
    simp [amounts,hs,canonical_value h c hc b,hn,hz]

theorem zero_fits (xs ys : List Nat) (hl : xs.length = ys.length) (hz : xs.sum = 0) :
    List.Forall₂ (· ≤ ·) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.sum_cons] at hz
      exact List.Forall₂.cons (by omega) (ih ys (by simpa using hl) (by omega))

theorem canonical_fits {decks g} (h : ActivatedGlobal.Live decks g) (hz : Zero g) :
    Fits g (canonical g) := by
  classical
  have hb : ∀ c ∈ g.combat.val,
      List.Forall₂ (· ≤ ·) (c.assigned.val.map UScalar.val) (amounts (canonical g) c) := by
    intro c hc
    apply zero_fits _ _ ?_ (hz c hc).1
    have hl := h.state.live.combat.combat.lengths (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    simpa [amounts,alloc.vec.Vec.length,TwoDeck.combat] using hl
  refine ⟨hb,?_,?_,?_,?_⟩
  · intro c hc
    simp [face,canonical,(hz c hc).2]
  · intro c hc hn
    simpa [face,canonical] using canonical_power h c hc hn
  · intro c hc hn
    have hs : (amounts (canonical g) c).sum = 0 := by
      simp [amounts,canonical_value h c hc,hn]
    refine ⟨equal_of_sum (hb c hc) ?_,?_⟩
    · exact (hz c hc).1.trans hs.symm
    · simpa [face,canonical] using (hz c hc).2
  · intro c hc
    simp [PlayerLegal,face,canonical]

theorem canonical_plan (decks : Fin 2 → cards.Deck) : Plan decks canonical :=
  fun _ h _ ho hz => canonical_fits (h.1 ho) hz

/-- A closed blocker boundary with the reachable reset protocol admits bounded
    completion. No caller supplies a damage domain or a legal-plan witness. -/
theorem finish_canonical {decks g} (h : State decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active,g.active,false⟩) (ho : g.outcome = none) :
    CombatReach.Bounded Game.apply 411 g
      (fun r => State decks r ∧ Finished g canonical r ∧ r.phase = .Main2) :=
  finish_complete h hp point protocol ho canonical (canonical_plan decks)

#print axioms finish_canonical
end ActivatedAllocationPlan

end
