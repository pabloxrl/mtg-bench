import Composition
import AdvancedAllocationZeros
import InteractionDecisionPhase

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationLegality
open AdvancedAllocationDomain

/-- A positive player allocation carries the same unordered lethal threshold
    that authorized its first point; subsequent blocker points preserve it. -/
def PlayerSafe (g : Game) : Prop := ∀ c ∈ g.combat.val,
  0 < c.assigned_player.val → AdvancedTrample.permitted g c = true

theorem lethal_mono (death : Bool) (toughness marked a b : Nat) (hab : a ≤ b)
    (ha : AdvancedKeywords.lethalAllocation death toughness marked a = true) :
    AdvancedKeywords.lethalAllocation death toughness marked b = true := by
  simp only [AdvancedKeywords.lethalAllocation,decide_eq_true_eq] at ha ⊢
  rcases ha with ha | ⟨hd,hpos⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hd,by omega⟩

theorem permitted_mono (g : Game) (c d : Combat)
    (ha : d.attacker = c.attacker) (hb : d.blockers = c.blockers)
    (hs : ∀ j : Nat, (c.assigned.val[j]!).val ≤ (d.assigned.val[j]!).val)
    (hp : AdvancedTrample.permitted g c = true) : AdvancedTrample.permitted g d = true := by
  unfold AdvancedTrample.permitted at hp ⊢
  rw [ha]
  split at hp
  · contradiction
  · rename_i p hfind
    simp only [Bool.and_eq_true] at hp ⊢
    refine ⟨hp.1,?_⟩
    unfold AdvancedTrample.allLethal at hp ⊢
    rw [hb]
    apply List.all_eq_true.mpr
    intro j hj
    have hl := List.all_eq_true.mp hp.2 j hj
    unfold AdvancedTrample.lethalAt at hl ⊢
    rw [hb]
    split at hl
    · contradiction
    · rename_i blocker hblock
      exact lethal_mono _ _ _ _ _ (hs j) hl

theorem permitted_allocate (g : Game) (i : Usize) (c : Combat)
    (xs : alloc.vec.Vec U16) (face : U16) (d : Combat) :
    AdvancedTrample.permitted (allocate g i c xs face) d = AdvancedTrample.permitted g d := rfl

theorem blocker_update {g : Game} (h : PlayerSafe g) (i : Usize) (c : Combat)
    (hc : c ∈ g.combat.val) (xs : alloc.vec.Vec U16)
    (hs : ∀ j : Nat, (c.assigned.val[j]!).val ≤ (xs.val[j]!).val) :
    PlayerSafe (allocate g i c xs c.assigned_player) := by
  intro d hd hp
  rw [permitted_allocate]
  simp only [allocate,alloc.vec.Vec.set_val_eq] at hd
  rcases List.mem_or_eq_of_mem_set hd with hd | rfl
  · exact h d hd hp
  · exact permitted_mono g c _ rfl rfl hs (h c hc hp)

theorem player_update {g : Game} (h : PlayerSafe g) (i : Usize) (c : Combat)
    (face : U16) (hp : AdvancedTrample.permitted g c = true) :
    PlayerSafe (allocate g i c c.assigned face) := by
  intro d hd hpos
  rw [permitted_allocate]
  simp only [allocate,alloc.vec.Vec.set_val_eq] at hd
  rcases List.mem_or_eq_of_mem_set hd with hd | rfl
  · exact h d hd hpos
  · exact hp

theorem zero {g : Game} (hz : ∀ c ∈ g.combat.val, c.assigned_player.val = 0) : PlayerSafe g := by
  intro c hc hp
  have := hz c hc
  omega

theorem finish (g : Game) : PlayerSafe (AdvancedClock.finish g) := by
  intro c hc
  simp [AdvancedClock.finish,alloc.vec.Vec.new] at hc

theorem advance {g r} (h : PlayerSafe g) (he : AdvancedAdvance.Transition g r) : PlayerSafe r := by
  cases he with
  | pending => exact h
  | terminal => exact zero (AdvancedAllocationZeros.finished _)
  | normal resolved pruned hn effect live normal frame retained =>
    exact zero (AdvancedAllocationZeros.entries retained)
  | early resolved pruned hn effect live first frame retained =>
    exact zero (AdvancedAllocationZeros.entries retained)

theorem non_damage_zero_pure {decks s} (h : TwoDeck.Valid decks s)
    (hp : s.phase ≠ .damage) (c : TwoDeck.Combat) (hc : c ∈ s.combat) : c.assignedPlayer = 0 := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,h12,h13,_,_,_,_,_,h16,_,_,h19,_,_⟩
  cases hs : s.phase with
  | mulligan => rw [(h12 hs).2.2.2.2] at hc; contradiction
  | bottom => rw [(h13 hs).2.2.2] at hc; contradiction
  | main1 => rw [h16 (Or.inl hs)] at hc; contradiction
  | main2 => rw [h16 (Or.inr (Or.inl hs))] at hc; contradiction
  | cleanup => rw [h16 (Or.inr (Or.inr hs))] at hc; contradiction
  | attack => exact ((h19 c hc).2.2.2.2.1 hs).2.2
  | block => have hz := (h19 c hc).2.2.2.2.2 hs; omega
  | damage => exact False.elim (hp hs)

theorem non_damage {decks g} (h : ActivatedGlobal.Live decks g) (hp : g.phase ≠ .Damage) : PlayerSafe g := by
  apply zero
  intro c hc
  exact (h.zero (Or.inl hp) (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)).1

abbrev ZeroFace := AdvancedAllocationZeros.ZeroFace

def Invariant (g : Game) : Prop := PlayerSafe g ∧ (InteractionInvariant.HasPriority g → ZeroFace g)

theorem non_damage_zero {decks g} (h : ActivatedGlobal.Live decks g) (hp : g.phase ≠ .Damage) : ZeroFace g := by
  intro c hc
  exact (h.zero (Or.inl hp) (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)).1

abbrev Ordinary := AdvancedAllocationZeros.Ordinary

theorem damage_not_ordinary {g actions a} (hm : InterfaceMenu.Menu g actions)
    (hp : g.phase = .Damage) (point : g.priority_point = none) (ha : a ∈ actions) (hn : Ordinary a) : False := by
  unfold InterfaceMenu.Menu at hm
  simp only [hp,point,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hm
  split at hm
  · rw [hm] at ha; contradiction
  · rcases hm with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩
    · simp only [List.mem_singleton] at ha
      subst a; exact hn
    · simp only [AdvancedMenus.choices,List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · split at ha <;> simp_all [Ordinary,AdvancedAllocationZeros.Ordinary]
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; exact hn
      · simp only [List.mem_singleton] at ha
        subst a; exact hn

theorem point_mono (xs : alloc.vec.Vec U16) (k : Usize) (v : U16)
    (hk : k.val < xs.val.length) (hv : xs.val[k.val]!.val ≤ v.val) :
    ∀ j : Nat, xs.val[j]!.val ≤ (xs.set k v).val[j]!.val := by
  intro j
  simp only [alloc.vec.Vec.set_val_eq]
  by_cases hj : j = k.val
  · subst j
    have hset : (xs.val.set k.val v)[k.val]? = some v := by
      rw [List.getElem?_eq_getElem (by simpa using hk),List.getElem_set_self]
    simpa only [getElem!_def,hset,Option.getD_some] using hv
  · simp [List.getElem?_set,hj,Ne.symm hj]

theorem effects {decks g a r actions} (h : ActivatedGlobal.Inv decks g) (hs : Invariant g)
    (hm : InterfaceMenu.Menu g actions) (ha : a ∈ actions)
    (he : Composition.Effect g a r) : Invariant r := by
  have live : g.outcome = none := by
    cases outcome : g.outcome with
    | none => rfl
    | some result => simp [InterfaceMenu.Menu,outcome] at hm; subst actions; simp at ha
  cases a with
  | PlaceTrigger _ _ | RemoveUnplaceableTrigger _ => exact False.elim he
  | Assign attacker blocker =>
    obtain ⟨point,phase⟩ := InteractionDecisionPhase.closed h (a := .Assign attacker blocker) trivial hm ha
    have phase : g.phase = .Damage := phase
    obtain ⟨i,k,c,v,hc,_,_,hk,hv,had⟩ := he
    refine ⟨advance (blocker_update hs.1 i c (List.mem_of_getElem? hc) _
      (point_mono c.assigned k v hk (by omega))) had,?_⟩
    apply AdvancedAllocationZeros.advance_priority _ _ had
    · exact phase
    · exact point
  | AssignPlayer attacker =>
    obtain ⟨point,phase⟩ := InteractionDecisionPhase.closed h (a := .AssignPlayer attacker) trivial hm ha
    have phase : g.phase = .Damage := phase
    obtain ⟨i,c,v,_,_,hp,_,had⟩ := he
    refine ⟨advance (player_update hs.1 i c v hp) had,?_⟩
    apply AdvancedAllocationZeros.advance_priority _ _ had
    · exact phase
    · exact point
  | Concede =>
    rw [he]
    exact hs
  | Keep | Mulligan | Bottom _ | PlayLand _ | CastPaid _ _ | CastTargeted _ _ _ | ActivateMana _ | Activate _ _ _ |
      Pass | Attack _ | FinishAttacks | Block _ _ | FinishBlocks | Discard _ =>
    have before : ZeroFace g := by
      by_cases priority : InteractionInvariant.HasPriority g
      · exact hs.2 priority
      · have point : g.priority_point = none := by
          cases hp : g.priority_point with
          | none => rfl
          | some w => exact False.elim (priority (by simp [InteractionInvariant.HasPriority,hp]))
        exact non_damage_zero (h live) (fun phase => damage_not_ordinary hm phase point ha True.intro)
    have after := AdvancedAllocationZeros.ordinary before (by trivial) he
    exact ⟨zero after,fun _ => after⟩

theorem step {decks g} (h : InterfaceSafety.Domain decks g) (hs : Invariant g)
    (p : Player) (a : Action) : Game.apply g p a ⦃ r =>
      InterfaceSafety.Domain decks r.2 ∧ Invariant r.2 ⦄ := by
  apply WP.spec_mono (Composition.step_refines h p a)
  rintro ⟨result,r⟩ ⟨he,hr⟩
  refine ⟨hr,?_⟩
  cases result with
  | Ok unit =>
    obtain ⟨ho,hp,actions,hm,ha⟩ := he.1.mp rfl
    exact effects h hs hm ha (he.2.2 rfl)
  | Err err => rw [he.2.1 err rfl]; exact hs

theorem history {decks g} (h : InterfaceSafety.Domain decks g) (hs : Invariant g)
    (xs : List (Player × Action)) : InterfaceReplay.replay g xs ⦃ r =>
      InterfaceSafety.Domain decks r ∧ Invariant r ⦄ := by
  induction xs generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro h hs
  | cons x xs ih =>
    unfold InterfaceReplay.replay
    step with step h hs x.1 x.2 as ⟨result,r,hr,hsr⟩
    exact ih hr hsr

/-- Allocation safety and cleared columns before priority are initialized and
preserved along every actual call, including spell responses and rejections. -/
theorem initialized_safe (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g past) ⦃ r =>
      InterfaceSafety.Domain (OpeningRound.get decks) r ∧ Invariant r ⦄ := by
  step with Composition.initial_refines seed decks legacy as ⟨g,hi,hg⟩
  apply history hg
  have empty : g.combat.val = [] := hi.2.1.2.2.2.2.2.2.1
  have cleared : ZeroFace g := by intro c member; rw [empty] at member; contradiction
  exact ⟨zero cleared,fun _ => cleared⟩

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g past) ⦃ r =>
      InterfaceSafety.Domain (OpeningRound.get decks) r ∧ PlayerSafe r ⦄ :=
  WP.spec_mono (initialized_safe seed decks legacy past) (fun _ h => ⟨h.1,h.2.1⟩)

#print axioms initialized_safe
end AdvancedAllocationLegality
