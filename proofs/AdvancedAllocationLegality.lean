import Composition
import AdvancedAllocationComplete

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
  | normal | early_terminal | early_normal => exact finish _
  | early_pending first second i hn hf he ho hr hp =>
    apply zero
    intro c hc
    exact (AdvancedAllocationTargets.pruned_zero hr c hc).2

theorem non_damage_zero_pure {decks s} (h : TwoDeck.Valid decks s)
    (hp : s.phase ≠ .damage) (c : TwoDeck.Combat) (hc : c ∈ s.combat) : c.assignedPlayer = 0 := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,h12,h13,_,_,h16,_,_,h19,_,_⟩
  cases hs : s.phase with
  | mulligan => rw [(h12 hs).2.2.2.2] at hc; contradiction
  | bottom => rw [(h13 hs).2.2.2] at hc; contradiction
  | main1 => rw [h16 (Or.inl hs)] at hc; contradiction
  | main2 => rw [h16 (Or.inr (Or.inl hs))] at hc; contradiction
  | cleanup => rw [h16 (Or.inr (Or.inr hs))] at hc; contradiction
  | attack => exact ((h19 c hc).2.2.2.2.1 hs).2.2
  | block => have hz := (h19 c hc).2.2.2.2.2 hs; omega
  | damage => exact False.elim (hp hs)

theorem non_damage {decks g} (h : CombatInvariant.Inv decks g) (hp : g.phase ≠ .Damage) : PlayerSafe g := by
  apply zero
  intro c hc
  have hpure : (TwoDeck.abstract g).phase ≠ .damage := by
    cases hs : g.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase]
  exact non_damage_zero_pure h.valid hpure (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)

def ZeroFace (g : Game) : Prop := ∀ c ∈ g.combat.val, c.assigned_player.val = 0

theorem non_damage_zero {decks g} (h : CombatInvariant.Inv decks g) (hp : g.phase ≠ .Damage) : ZeroFace g := by
  intro c hc
  have hpure : (TwoDeck.abstract g).phase ≠ .damage := by
    cases hs : g.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase]
  exact non_damage_zero_pure h.valid hpure (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)

def Ordinary : Action → Prop
  | .Assign _ _ | .AssignPlayer _ | .FinishBlocks | .Concede => False
  | _ => True

theorem advance_opening (g : Game) : (Mulligan.advanceGame g).combat = g.combat := by
  unfold Mulligan.advanceGame
  split_ifs <;> rfl

theorem declaration_combat {g r m} (he : OpeningTransition.DeclarationEffect g m r) : r.combat = g.combat := by
  unfold OpeningTransition.DeclarationEffect at he
  dsimp only at he
  split at he
  · rw [he]; rfl
  · obtain ⟨ss,rr,kk,mm,bb,_,rfl⟩ := he
    exact advance_opening _

theorem cleanup_combat {g r} (he : TurnCleanup.Effect g r) : r.combat = g.combat := by
  unfold TurnCleanup.Effect at he
  split at he
  · rw [he]
  · obtain ⟨s0,s1,ready,library,hand,turn,_,_,_,_,he⟩ := he
    rcases he with ⟨_,_,_,rfl⟩ | ⟨c,_,_,rfl⟩ <;> rfl

theorem ordinary_zero {g a r} (hz : ZeroFace g) (hn : Ordinary a)
    (he : Composition.Effect g a r) : ZeroFace r := by
  cases a with
  | Assign _ _ | AssignPlayer _ | FinishBlocks | Concede => contradiction
  | Keep | Mulligan => intro c hc; rw [declaration_combat he.1] at hc; exact hz c hc
  | Bottom i =>
    obtain ⟨hand,library,b,_,_,_,rfl⟩ := he
    intro c hc
    rw [advance_opening] at hc
    exact hz c hc
  | PlayLand i =>
    obtain ⟨hand,board,next,_,_,_,rfl⟩ := he
    exact hz
  | Cast i =>
    obtain ⟨ids,_,hand,board,next,_,_,_,rfl⟩ := he
    exact hz
  | Pass =>
    simp only [Composition.Effect] at he
    split at he
    · rw [he]; exact hz
    · intro c hc; rw [cleanup_combat he] at hc; exact hz c hc
  | FinishAttacks =>
    simp only [Composition.Effect] at he
    split at he <;> rw [he] <;> exact hz
  | Attack id =>
    obtain ⟨n,p,board,combat,_,_,_,_,hcombat,rfl⟩ := he
    intro c hc
    change c ∈ combat.val at hc
    rw [hcombat] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hz c hc
    · simp only [List.mem_singleton] at hc
      rw [hc]; rfl
  | Block blocker attacker =>
    obtain ⟨n,c,blockers,assigned,combat,_,hc,_,_,_,hcombat,rfl⟩ := he
    intro d hd
    change d ∈ combat.val at hd
    rw [hcombat] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact hz d hd
    · exact hz c (List.mem_of_getElem? hc)
  | Discard i =>
    obtain ⟨hand,grave,_,_,he⟩ := he
    intro c hc
    rw [cleanup_combat he] at hc
    exact hz c hc

theorem damage_not_ordinary {g actions a} (hm : InterfaceMenu.Menu g actions)
    (hp : g.phase = .Damage) (ha : a ∈ actions) (hn : Ordinary a) : False := by
  unfold InterfaceMenu.Menu at hm
  rw [hp] at hm
  split at hm
  · rw [hm] at ha; contradiction
  · rcases hm with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩
    · simp only [List.mem_singleton] at ha
      subst a; exact hn
    · simp only [AdvancedMenus.choices,List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · split at ha <;> simp_all [Ordinary]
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

theorem effects {decks g a r actions} (h : CombatInvariant.Inv decks g) (hs : PlayerSafe g)
    (hm : InterfaceMenu.Menu g actions) (ha : a ∈ actions)
    (he : Composition.Effect g a r) : PlayerSafe r := by
  cases a with
  | Assign attacker blocker =>
    obtain ⟨i,k,c,v,hc,_,_,hk,hv,had⟩ := he
    apply advance _ had
    exact blocker_update hs i c (List.mem_of_getElem? hc) _ (point_mono c.assigned k v hk (by omega))
  | AssignPlayer attacker =>
    obtain ⟨i,c,v,_,_,hp,_,had⟩ := he
    exact advance (player_update hs i c v hp) had
  | Concede =>
    rw [he]
    exact hs
  | FinishBlocks =>
    have hp : g.phase ≠ .Damage := by
      intro hp
      unfold InterfaceMenu.Menu at hm
      rw [hp] at hm
      split at hm
      · rw [hm] at ha; contradiction
      · rcases hm with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩ <;> simp [AdvancedMenus.choices] at ha
    obtain ⟨initial,_,hf,had⟩ := he
    apply advance _ had
    apply zero
    rw [hf]
    exact non_damage_zero (g := g) h hp
  | Keep | Mulligan | Bottom _ | PlayLand _ | Cast _ | Pass | Attack _ | FinishAttacks | Block _ _ | Discard _ =>
    have hp : g.phase ≠ .Damage := fun hp => damage_not_ordinary hm hp ha True.intro
    apply zero
    apply ordinary_zero (non_damage_zero h hp) ?_ he
    trivial

theorem step {decks g} (h : InterfaceSafety.Domain decks g) (hs : PlayerSafe g)
    (p : Player) (a : Action) : Game.apply g p a ⦃ r =>
      InterfaceSafety.Domain decks r.2 ∧ PlayerSafe r.2 ⦄ := by
  apply WP.spec_mono (Composition.step_refines h p a)
  rintro ⟨result,r⟩ ⟨he,hr⟩
  refine ⟨hr,?_⟩
  cases result with
  | Ok unit =>
    obtain ⟨ho,hp,actions,hm,ha⟩ := he.1.mp rfl
    exact effects h.state.toInv hs hm ha (he.2.2 rfl)
  | Err err => rw [he.2.1 err rfl]; exact hs

theorem history {decks g} (h : InterfaceSafety.Domain decks g) (hs : PlayerSafe g)
    (xs : List (Player × Action)) : InterfaceReplay.replay g xs ⦃ r =>
      InterfaceSafety.Domain decks r ∧ PlayerSafe r ⦄ := by
  induction xs generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro h hs
  | cons x xs ih =>
    unfold InterfaceReplay.replay
    step with step h hs x.1 x.2 as ⟨result,r,hr,hsr⟩
    exact ih hr hsr

/-- The extra player-column condition is initialized and preserved along every
    actual history, including rejected actions, rather than supplied by callers. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g past) ⦃ r =>
      InterfaceSafety.Domain (OpeningRound.get decks) r ∧ PlayerSafe r ⦄ := by
  step with Composition.initial_refines seed decks as ⟨g,hi,hg⟩
  apply history hg
  apply non_damage hg.state.toInv
  have hp := hi.2.1.2.2.1
  rw [hp]
  decide

end AdvancedAllocationLegality
