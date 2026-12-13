import AllocationBatch

open Aeneas Aeneas.Std mtg_engine
namespace AllocationMatrix
open CombatAllocationPlan

def Point (g : Game) (attacker blocker : U8) (v : Nat) : Prop :=
  ∃ c ∈ g.combat.val, c.attacker = attacker ∧ ∃ k : Nat,
    c.blockers.val[k]? = some blocker ∧ v = c.assigned.val[k]!.val

theorem point_unique {g a b x y}
    (ha : (g.combat.val.map Combat.attacker).Nodup)
    (hb : ∀ c ∈ g.combat.val, c.blockers.val.Nodup)
    (hx : Point g a b x) (hy : Point g a b y) : x = y := by
  obtain ⟨c,hc,hca,i,hi,hx⟩ := hx
  obtain ⟨d,hd,hda,j,hj,hy⟩ := hy
  have he : c = d := List.inj_on_of_nodup_map ha hc hd (hca.trans hda.symm)
  subst d
  obtain ⟨hib,hiv⟩ := List.getElem_of_getElem? hi
  obtain ⟨hjb,hjv⟩ := List.getElem_of_getElem? hj
  have hij : i = j := (hb c hc).getElem_inj_iff.mp (hiv.trans hjv.symm)
  rw [hx,hy,hij]

/-- Every well-formed finite assignment matrix defines a target function. The
function is constructed from its entries; it is not assumed to exist. -/
theorem target_exists (g : Game)
    (ha : (g.combat.val.map Combat.attacker).Nodup)
    (hb : ∀ c ∈ g.combat.val, c.blockers.val.Nodup)
    (hlen : ∀ c ∈ g.combat.val, c.assigned.val.length = c.blockers.val.length) :
    ∃ t : Target, Full g t := by
  classical
  let t : Target := fun a b => if h : ∃ v, Point g a b v then Classical.choose h else 0
  refine ⟨t,?_⟩
  intro c hc
  apply List.ext_getElem
  · simp only [List.length_map,targetList]; exact hlen c hc
  · intro k hk hk'
    have hka : k < c.assigned.val.length := by simpa using hk
    have hkb : k < c.blockers.val.length := by simpa [targetList] using hk'
    have hx : Point g c.attacker c.blockers.val[k] c.assigned.val[k]!.val :=
      ⟨c,hc,rfl,k,by simp [hkb],rfl⟩
    have ht : t c.attacker c.blockers.val[k] = c.assigned.val[k]!.val := by
      dsimp only [t]
      split_ifs with h
      · exact point_unique ha hb (Classical.choose_spec h) hx
      · exact False.elim (h ⟨_,hx⟩)
    simpa [targetList,getElem!_pos c.assigned.val k hka] using ht.symm

theorem snapshot_ids {decks before full} (hg : InterfaceSafety.Domain decks before)
    (hs : snapshot full = snapshot before) :
    (full.combat.val.map Combat.attacker).Nodup ∧
      ∀ c ∈ full.combat.val, c.blockers.val.Nodup := by
  have hshape : full.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)) =
      before.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)) :=
    congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2) hs
  have ha := congrArg (List.map Prod.fst) hshape
  simp only [List.map_map,Function.comp_def] at ha
  have hb := congrArg (List.flatMap (fun x => x.2.1.val)) hshape
  simp only [List.flatMap_map,Function.comp_def] at hb
  have hna : (before.combat.val.map (fun c => c.attacker.val)).Nodup := by
    rcases hg.state.toInv.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_,_⟩
    simpa [TwoDeck.abstract,TwoDeck.combat,List.map_map,Function.comp_def] using hn
  have hnb : (before.combat.val.flatMap (fun c => c.blockers.val.map UScalar.val)).Nodup := by
    rcases hg.state.toInv.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_⟩
    simpa [TwoDeck.abstract,TwoDeck.combat,List.flatMap_map,Function.comp_def] using hn
  constructor
  · rw [ha]
    apply List.Nodup.of_map (f := fun x : U8 => x.val)
    simpa [List.map_map,Function.comp_def] using hna
  · have hn : (full.combat.val.flatMap (fun c => c.blockers.val)).Nodup := by
      rw [hb]
      apply List.Nodup.of_map (f := fun x : U8 => x.val)
      simpa [List.map_flatMap,Function.comp_def] using hnb
    exact (List.nodup_flatMap.mp hn).1

/-- Reverse soundness produces an actual legal target, rather than asking the
caller to supply a target that happens to match the completed matrix. -/
theorem resolved_target {decks g after} (hg : InterfaceSafety.Domain decks g)
    (h : AllocationBatch.Resolved g after) :
    ∃ t, LegalTarget g t ∧ CombatAllocationPlan.Resolved g t after := by
  obtain ⟨full,hs,hd,hn,hlegal,he⟩ := h
  have hu := snapshot_ids hg hs
  obtain ⟨t,ht⟩ := target_exists full hu.1 hu.2 (fun c hc => (hd.references c hc).1)
  exact ⟨t,AllocationBatch.target_legal hs ht hlegal,full,hs,ht,he⟩

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Damage → ∀ xs last, AllocationBatch.Prefix g xs last → last.phase = .Main2 →
        ∃ t, LegalTarget g t ∧ CombatAllocationPlan.Resolved g t last ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks past)
  rintro g ⟨initial,hi,history,hg⟩ hp xs last h hl
  exact resolved_target hg (AllocationBatch.sound hg hp h hl)

theorem finish_sound {decks g middle xs last} (hg : InterfaceSafety.Domain decks g)
    (hr : Game.apply g g.actor .FinishBlocks = .ok (.Ok (),middle))
    (run : AllocationBatch.Prefix middle xs last) (hlast : last.phase = .Main2) :
    ∃ t, LegalTarget g t ∧ CombatAllocationPlan.Resolved g t last := by
  have hs := Composition.step_refines hg g.actor .FinishBlocks
  rw [hr] at hs
  simp only [WP.spec_ok] at hs
  have he := hs.1.2.2 rfl
  apply resolved_target hg
  rcases he with ⟨hn,he⟩ | ⟨i,hn,hm⟩
  · have hp : middle.phase = .Main2 := by
      obtain ⟨damage,f,life,m0,m1,out0,out1,hd,hf,hl,hm0,hm1,hk0,hk1,rfl⟩ := he
      rfl
    obtain ⟨_,rfl⟩ := AllocationBatch.stopped hs.2 hp run
    have hd := (CombatSnapshot.domain hg.state.toInv).phase_actor .Damage g.active
    exact ⟨{g with phase := .Damage,actor := g.active},rfl,hd,hn,CombatPending.none_full hd.toDomain hn,he⟩
  · subst middle
    have hresolved := AllocationBatch.sound hs.2 (by rfl) run hlast
    exact hresolved

theorem initialized_finish (seed : U64) (decks : Array cards.Deck 2#usize)
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Block → g.outcome = none →
        Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧
          ∀ xs last, AllocationBatch.Prefix r.2 xs last → last.phase = .Main2 →
            ∃ t, LegalTarget g t ∧ CombatAllocationPlan.Resolved g t last ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks past)
  rintro g ⟨initial,hi,history,hg⟩ hp ho
  obtain ⟨⟨result,middle⟩,hr,hok,hd⟩ := InterfaceClone.returns
    (CombatInvariant.finish_blocks_valid hg.state.toInv hp ho)
  dsimp only at hok
  rw [hok] at hr
  rw [hr]
  simp only [WP.spec_ok]
  exact ⟨True.intro,fun xs last run hlast => finish_sound hg hr run hlast⟩

end AllocationMatrix
