import DecisionTrace

open Aeneas Aeneas.Std mtg_engine
namespace AllocationBatch
open CombatAllocationPlan CombatSnapshot CombatIncrement CombatAllocation

theorem menu_assign_phase {g actions i j} (hm : InterfaceMenu.Menu g actions)
    (ha : Action.Assign i j ∈ actions) : g.phase = .Damage := by
  cases ho : g.outcome with
  | some o => simp [InterfaceMenu.Menu,ho] at hm; simp_all
  | none =>
    cases hp : g.phase with
    | Main1 | Main2 =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rw [hm] at ha
      simp only [DeploymentMenus.menu,DeploymentMenus.menuPrefix,List.mem_append,
        List.mem_cons,List.mem_singleton,reduceCtorEq,List.not_mem_nil,false_or,or_false,List.mem_flatMap] at ha
      obtain ⟨j,hj,hchoice⟩ := ha
      unfold DeploymentMenus.choices at hchoice
      split at hchoice
      · simp at hchoice
      · split_ifs at hchoice <;> simp_all
    | Mulligan =>
      simp only [InterfaceMenu.Menu,ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at hm
      rw [hm] at ha
      split at ha <;> simp_all
    | Bottom =>
      simp [InterfaceMenu.Menu,ho,hp,OpeningActions.bottoms] at hm
      rw [hm] at ha; simp at ha
    | Attack =>
      simp [InterfaceMenu.Menu,ho,hp,CombatAPI.attackMenu,CombatMenus.attacks] at hm
      rw [hm] at ha; simp at ha
    | Block =>
      simp [InterfaceMenu.Menu,ho,hp,CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices] at hm
      rw [hm] at ha
      simp only [List.mem_append,List.mem_cons,List.mem_singleton,reduceCtorEq,List.not_mem_nil,false_or,or_false,List.mem_flatMap] at ha
      obtain ⟨p,hp,hcast⟩ := ha
      unfold CombatMenus.blockChoices at hcast
      split_ifs at hcast <;> simp_all
    | Damage => rfl
    | Cleanup =>
      simp [InterfaceMenu.Menu,ho,hp,TurnMenus.discards] at hm
      rw [hm] at ha; simp at ha

inductive Prefix : Game → List (U8 × U8) → Game → Prop where
  | nil (g) : Prefix g [] g
  | cons {g a b middle choices last} : Game.apply g g.actor (.Assign a b) = .ok (.Ok (),middle) →
      Prefix middle choices last → Prefix g ((a,b)::choices) last

theorem stopped {decks g xs last} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Main2) (h : Prefix g xs last) : xs = [] ∧ last = g := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons g a b middle choices last hr tail =>
    have hs := Composition.step_refines hg g.actor (.Assign a b)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    obtain ⟨_,_,actions,hm,ha⟩ := hs.1.1.mp rfl
    have he := menu_assign_phase hm ha
    simp_all

/-- The complete allocation matrix retains blocker identities and each natural
assigned amount. All blocked attackers assign exactly their power; no ordering,
lethal-first restriction or cap by blocker toughness is added. -/
def Resolved (before after : Game) : Prop :=
  ∃ full, snapshot full = snapshot before ∧ CombatSnapshot.Domain full ∧
    CombatPending.Next full none ∧
    (∀ c ∈ full.combat.val, c.blockers.val ≠ [] →
      total c.assigned.val = CombatPending.attackPower full c.attacker) ∧
    CombatResolution.Effect full after

theorem sound {decks g xs last} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Damage) (h : Prefix g xs last) (hlast : last.phase = .Main2) :
    Resolved g last := by
  induction h with
  | nil g => simp_all
  | @cons g a b middle choices last hr tail ih =>
    have hs := Composition.step_refines hg g.actor (.Assign a b)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    have effect := hs.1.2.2 rfl
    obtain ⟨i,k,c,v,hic,hatt,hkb,hk,hv,hpower,he⟩ := effect
    have hc : c ∈ g.combat.val := List.mem_of_getElem? hic
    have htotal : total (c.assigned.set k v).val = total c.assigned.val + 1 := by
      rw [alloc.vec.Vec.set_val_eq]
      exact total_increment c.assigned.val k.val v hk (by simpa [getElem!_pos c.assigned.val k.val hk] using hv)
    have hsum : total (c.assigned.set k v).val ≤ CombatPending.attackPower g c.attacker := by
      rw [htotal,hatt]; omega
    have hmid := domain_update (domain hg.state.toInv) i c hc (c.assigned.set k v)
      (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) hsum
    have hsnap := snapshot_update g i c hic (c.assigned.set k v)
    rcases he with ⟨hnone,heffect⟩ | ⟨next,hnext,hmiddle⟩
    · have hphase : middle.phase = .Main2 := by
        obtain ⟨damage,f,life,m0,m1,out0,out1,hd,hf,hl,hm0,hm1,hk0,hk1,rfl⟩ := heffect
        rfl
      obtain ⟨_,rfl⟩ := stopped hs.2 hphase tail
      exact ⟨_,hsnap,hmid,hnone,CombatPending.none_full hmid.toDomain hnone,heffect⟩
    · subst middle
      obtain ⟨full,hsnapshot,hfull,hn,hlegal,heffect⟩ := ih hs.2 hp hlast
      exact ⟨full,hsnapshot.trans hsnap,hfull,hn,hlegal,heffect⟩

/-- The matrix-based soundness statement agrees with the combat stage's target
function specification. Only assignment amounts are omitted by snapshot. -/
theorem target_legal {before full t} (hs : snapshot full = snapshot before)
    (hf : Full full t)
    (hl : ∀ c ∈ full.combat.val, c.blockers.val ≠ [] →
      total c.assigned.val = CombatPending.attackPower full c.attacker) :
    LegalTarget before t := by
  have hseats : full.seats = before.seats := congrArg (fun x => x.1) hs
  have hactive : full.active = before.active := congrArg (fun x => x.2.1) hs
  have hcombat : full.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)) =
      before.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)) :=
    congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2) hs
  intro c hc hb
  have hm : (c.attacker,c.blockers,c.blocked) ∈
      full.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)) := by
    rw [hcombat]; exact List.mem_map.mpr ⟨c,hc,rfl⟩
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
  have ha : d.attacker = c.attacker := congrArg Prod.fst he
  have hblocks : d.blockers = c.blockers := congrArg (fun x => x.2.1) he
  have ht := hl d hd (by simpa only [hblocks] using hb)
  have heq := hf d hd
  have hsum : (targetList t d).sum = total d.assigned.val := by
    rw [← heq]; rfl
  rw [← hsum] at ht
  simpa only [targetList,ha,hblocks,CombatPending.attackPower,CombatPending.board,
    hseats,hactive] using ht

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Damage → ∀ xs last, Prefix g xs last → last.phase = .Main2 →
        Resolved g last ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks past)
  rintro g ⟨initial,hi,history,hg⟩ hp xs last h hl
  exact sound hg hp h hl

end AllocationBatch
