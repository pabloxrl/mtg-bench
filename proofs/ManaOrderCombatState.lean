import ManaOrderResolution

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderCombatState
open ManaObservation ManaOrder

theorem finish {g h} (e : State g h) : State (AdvancedClock.finish g) (AdvancedClock.finish h) :=
  {e with phase := rfl, combat := rfl, first_step := rfl, early := rfl}

theorem finished {g h} (e : State g h) :
    State (InteractionCombatAdvance.finished g) (InteractionCombatAdvance.finished h) :=
  {e with
    phase := rfl, combat := rfl, first_step := rfl, early := rfl,
    priority_point := rfl, actor := e.active}

theorem next_step {g h} (e : State g h) : State (AdvancedClock.nextStep g) (AdvancedClock.nextStep h) :=
  {e with first_step := rfl}

theorem live {g h} (e : State g h) (p : Player) (id : U8) :
    AdvancedSurvivors.live g p id = AdvancedSurvivors.live h p id := by
  have he := congrArg Option.isSome (lookup_equal e p id)
  simpa only [Option.isSome_map,AdvancedSurvivors.live,AdvancedSurvivors.board,ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt] using he

theorem entries {g h} (e : State g h) (cs : List Combat) :
    AdvancedSurvivors.entries g cs = AdvancedSurvivors.entries h cs := by
  have hl := live e
  have hb : ∀ ids, AdvancedSurvivors.Blockers g ids = AdvancedSurvivors.Blockers h ids := by
    intro ids
    unfold AdvancedSurvivors.Blockers
    rw [← e.active]
    congr 1
    funext id
    exact hl _ id
  unfold AdvancedSurvivors.entries
  have hfilter : cs.filter (fun c => AdvancedSurvivors.live g g.active c.attacker) =
      cs.filter (fun c => AdvancedSurvivors.live h h.active c.attacker) := by
    simp only [hl,e.active]
  rw [hfilter]
  congr 1
  funext c
  simp only [AdvancedSurvivors.entry,hb]

theorem scalar_list {ty} {xs ys : List (UScalar ty)}
    (he : xs.map UScalar.val = ys.map UScalar.val) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using he
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at he
      rw [UScalar.eq_of_val_eq he.1,ih he.2]

theorem combat_injective {a b : Combat} (he : TwoDeck.combat a = TwoDeck.combat b) : a = b := by
  have ha : a.attacker = b.attacker := UScalar.eq_of_val_eq (congrArg TwoDeck.Combat.attacker he)
  have hb : a.blockers = b.blockers := by
    apply alloc.vec.Vec.ext
    exact scalar_list (congrArg TwoDeck.Combat.blockers he)
  have hd : a.assigned = b.assigned := by
    apply alloc.vec.Vec.ext
    exact scalar_list (congrArg TwoDeck.Combat.assigned he)
  have hp : a.assigned_player = b.assigned_player := UScalar.eq_of_val_eq (congrArg TwoDeck.Combat.assignedPlayer he)
  have hk : a.blocked = b.blocked := congrArg TwoDeck.Combat.blocked he
  cases a; cases b; simp_all

theorem combat_list {xs ys : List Combat} (he : xs.map TwoDeck.combat = ys.map TwoDeck.combat) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using he
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at he
      rw [combat_injective he.1,ih he.2]

theorem pruned {g h a b} (e : State g h)
    (ha : AdvancedAdvance.Pruned g a) (hb : AdvancedAdvance.Pruned h b) : State a b := by
  have hc : a.combat = b.combat := by
    apply alloc.vec.Vec.ext
    apply combat_list
    rw [ha.2,hb.2,entries (next_step e),e.combat]
  rw [ha.1,hb.1]
  exact {next_step e with combat := hc}

theorem early {g h} (e : State g h) (p : Player) (id : U8) :
    AdvancedBegin.early g p id = AdvancedBegin.early h p id := by
  unfold AdvancedBegin.early
  apply ManaOrderResolution.lookup_observation e p id []
  intro a b he
  have h := ManaOrderResolution.attributes e he
  have temp : a.temporary = b.temporary := by simpa only [temporary] using congrArg Permanent.temporary he
  have token : a.token = b.token := by simpa only [ManaObservation.token] using congrArg Permanent.token he
  simp only [h.1,h.2.1,temp,token]

theorem combat_early {g h} (e : State g h) :
    AdvancedBegin.combatEarly g = AdvancedBegin.combatEarly h := by
  funext c
  unfold AdvancedBegin.combatEarly
  have he := early e
  have hf : ∀ p, AdvancedBegin.early g p = AdvancedBegin.early h p := fun p => funext (he p)
  simp only [hf,e.active]

theorem pending {g h} (e : State g h) (c : Combat) :
    AdvancedPending.pending g c = AdvancedPending.pending h c := by
  let f (game : Game) (p : Permanent) := AdvancedParticipation.eligible game p &&
    !c.blockers.val.isEmpty && decide (c.assigned_player.val + CombatAllocation.total c.assigned.val < (PermanentPower.effective p).toNat)
  have he := ManaOrderResolution.lookup_observation e g.active c.attacker false (f g) (f h) (by
    intro a b he
    have hat := ManaOrderResolution.attributes e he
    have temp : a.temporary = b.temporary := by simpa only [temporary] using congrArg Permanent.temporary he
    have projected (p : Permanent) : PermanentPower.effective (permanent p) = PermanentPower.effective p := by
      unfold permanent; split <;> rfl
    have power : PermanentPower.effective a = PermanentPower.effective b := by
      simpa only [projected] using congrArg PermanentPower.effective he
    simp only [f,hat.2.2,power])
  unfold AdvancedPending.pending
  rw [← e.active]
  change ((ManaGame.boardAt g g.active).find? _).any (f g) =
    ((ManaGame.boardAt h g.active).find? _).any (f h)
  cases hg : (ManaGame.boardAt g g.active).find? (fun p => p.id == c.attacker) <;>
    cases hh : (ManaGame.boardAt h g.active).find? (fun p => p.id == c.attacker) <;>
    simpa only [hg,hh,Option.any_none,Option.any_some] using he

theorem next {g h} (e : State g h) (i : Option Usize) :
    AdvancedPending.Next g i ↔ AdvancedPending.Next h i := by
  cases i <;> simp only [AdvancedPending.Next,e.combat,pending e]

theorem next_unique {g i j} (hi : AdvancedPending.Next g i) (hj : AdvancedPending.Next g j) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      obtain ⟨hb,c,hc,hp,_⟩ := hj
      have := hi c (List.mem_of_getElem? hc)
      simp_all
  | some i =>
    cases j with
    | none =>
      obtain ⟨hb,c,hc,hp,_⟩ := hi
      have := hj c (List.mem_of_getElem? hc)
      simp_all
    | some j =>
      obtain ⟨hib,c,hc,hcp,hfirst⟩ := hi
      obtain ⟨hjb,d,hd,hdp,hfirst'⟩ := hj
      have he : i.val = j.val := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hl | hl
        · have := hfirst' i.val hl c hc; simp_all
        · have := hfirst j.val hl d hd; simp_all
      rw [UScalar.eq_of_val_eq he]

end ManaOrderCombatState
