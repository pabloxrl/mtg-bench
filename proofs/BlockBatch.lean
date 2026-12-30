import Composition
import CombatBlockComplete

open Aeneas Aeneas.Std mtg_engine
namespace BlockBatch
open DeploymentAPI CombatBlockComplete

inductive Prefix : Game → List (U8 × U8) → Game → Prop where
  | nil (g) : Prefix g [] g
  | cons {g b a middle choices last} : Game.apply g g.actor (.Block b a) = .ok (.Ok (),middle) →
      Prefix middle choices last → Prefix g ((b,a)::choices) last

theorem effect_pairs {g b a middle} (h : Composition.Effect g (.Block b a) middle) :
    (pairs middle.combat.val).Perm (pairs g.combat.val ++ [(b,a)]) := by
  obtain ⟨i,c,bs,assigned,combat,hi,hic,hatt,hbs,has,hcombat,rfl⟩ := h
  have hci : g.combat.val[i.val] = c := by simpa [List.getElem?_eq_getElem hi] using hic
  unfold pairs
  rw [hcombat]
  apply CombatState.flatMap_set_append_perm _ (fun d => d.blockers.val.map (fun x => (x,d.attacker)))
    i.val _ (b,a) hi
  simp [hci,hbs,hatt]

theorem effect_back {g b a middle} (h : Composition.Effect g (.Block b a) middle)
    {x y} (hm : Action.Block x y ∈ CombatAPI.blockMenu middle) :
    Action.Block x y ∈ CombatAPI.blockMenu g := by
  obtain ⟨i,c,bs,assigned,combat,hi,hic,hatt,hbs,has,hcombat,rfl⟩ := h
  have hci : g.combat.val[i.val] = c := by simpa [List.getElem?_eq_getElem hi] using hic
  have hflat : (combat.val.flatMap (fun d => d.blockers.val)).Perm
      (g.combat.val.flatMap (fun d => d.blockers.val) ++ [b]) := by
    rw [hcombat]
    apply CombatState.flatMap_set_append_perm _ (fun d => d.blockers.val) i.val _ b hi
    simp [hci,hbs]
  have htargets : combat.val.map Combat.attacker = g.combat.val.map Combat.attacker := by
    rw [hcombat,List.map_set]
    have he : (g.combat.val.map Combat.attacker)[i.val]'(by simpa using hi) = c.attacker := by simp [hci]
    rw [← he]
    exact List.set_getElem_self _
  have hm' : Action.Block x y ∈ CombatMenus.blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val combat.val (seat g).board.val := by
    simpa [CombatAPI.blockMenu] using hm
  obtain ⟨hel,hunused,htarget⟩ := (CombatMenus.block_mem _ _ _ _ _).mp hm'
  apply List.mem_append_left
  apply (CombatMenus.block_mem _ _ _ _ _).mpr
  refine ⟨by simpa using hel,?_,?_⟩
  · intro d hd hdx
    have hb : x ∈ combat.val.flatMap (fun d => d.blockers.val) :=
      hflat.symm.subset (List.mem_append_left _ (List.mem_flatMap.mpr ⟨d,hd,hdx⟩))
    obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hb
    exact hunused e he hx
  · obtain ⟨d,hd,he⟩ := htarget
    have hy : y ∈ g.combat.val.map Combat.attacker := by
      rw [← htargets]; exact List.mem_map.mpr ⟨d,hd,he⟩
    exact List.mem_map.mp hy

theorem sound {decks g choices last} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none) (h : Prefix g choices last) :
    InterfaceSafety.Domain decks last ∧ last.phase = .Block ∧ last.outcome = none ∧
    (pairs last.combat.val).Perm (pairs g.combat.val ++ choices) ∧
    (∀ x ∈ choices, Action.Block x.1 x.2 ∈ CombatAPI.blockMenu g) := by
  induction h with
  | nil g => exact ⟨hg,hp,ho,by simp,by simp⟩
  | @cons g b a middle choices last hr tail ih =>
    have hs := Composition.step_refines hg g.actor (.Block b a)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    have effect := hs.1.2.2 rfl
    have phase : middle.phase = .Block ∧ middle.outcome = none := by
      obtain ⟨n,c,bs,assigned,combat,hn,hc,hid,hb,has,hcomb,rfl⟩ := effect
      exact ⟨hp,ho⟩
    have nextPoint : middle.priority_point = none := by
      obtain ⟨i,c,bs,assigned,combat,_,_,_,_,_,_,rfl⟩ := effect
      exact point
    obtain ⟨hl,hlp,hlo,hpairs,hlegal⟩ := ih hs.2 phase.1 nextPoint phase.2
    have first : Action.Block b a ∈ CombatAPI.blockMenu g := by
      obtain ⟨_,_,actions,hm,ha⟩ := hs.1.1.mp rfl
      have hm' : actions = CombatAPI.blockMenu g := by simpa [InterfaceMenu.Menu,ho,hp,point] using hm
      simpa only [hm'] using ha
    refine ⟨hl,hlp,hlo,?_,?_⟩
    · have he := hpairs.trans ((effect_pairs effect).append_right choices)
      simpa [List.append_assoc] using he
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x; exact first
      · exact effect_back effect (hlegal x hx)

theorem distinct {decks g choices last} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none) (h : Prefix g choices last) :
    (choices.map Prod.fst).Nodup := by
  obtain ⟨hl,_,hlo,he,_⟩ := sound hg hp point ho h
  have hn : (last.combat.val.flatMap (fun c => c.blockers.val.map UScalar.val)).Nodup := by
    simpa [TwoDeck.combat,List.flatMap_map,Function.comp_def] using (hl hlo).state.live.combat.combat.blockers
  have hn' : ((pairs last.combat.val).map Prod.fst).Nodup := by
    apply List.Nodup.of_map (f := fun x : U8 => x.val)
    simpa [pairs,List.map_flatMap,List.map_map,Function.comp_def] using hn
  have hn'' := ((he.map Prod.fst).nodup_iff).mp hn'
  rw [List.map_append] at hn''
  exact (List.nodup_append.mp hn'').2.1

theorem complete {decks g} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none)
    (choices : List (U8 × U8)) (hl : Legal g choices) : ∃ last, Prefix g choices last := by
  induction choices generalizing g with
  | nil => exact ⟨g,.nil g⟩
  | cons x xs ih =>
    have hx := hl.2 x (by simp)
    have hnd := List.nodup_cons.mp hl.1
    obtain ⟨⟨result,middle⟩,hr,hok,hinv⟩ := InterfaceClone.returns
      (ActivatedGlobalDeclarations.block decks g (hg ho) ho hp point x.1 x.2 hx)
    dsimp only at hok
    rw [hok] at hr
    have hs := Composition.step_refines hg g.actor (.Block x.1 x.2)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    have effect := hs.1.2.2 rfl
    obtain ⟨i,c,bs,assigned,combat,hi,hic,hatt,hbs,has,hcombat,rfl⟩ := effect
    have hci : g.combat.val[i.val] = c := by simpa [List.getElem?_eq_getElem hi] using hic
    have hflat : (combat.val.flatMap (fun d => d.blockers.val)).Perm
        (g.combat.val.flatMap (fun d => d.blockers.val) ++ [x.1]) := by
      rw [hcombat]
      apply CombatState.flatMap_set_append_perm _ (fun d => d.blockers.val) i.val _ x.1 hi
      simp [hci,hbs]
    have htargets : combat.val.map Combat.attacker = g.combat.val.map Combat.attacker := by
      rw [hcombat,List.map_set]
      have he : (g.combat.val.map Combat.attacker)[i.val]'(by simpa using hi) = c.attacker := by simp [hci]
      rw [← he]
      exact List.set_getElem_self _
    have hpairs : (pairs combat.val).Perm (pairs g.combat.val ++ [x]) := by
      unfold pairs
      rw [hcombat]
      apply CombatState.flatMap_set_append_perm _ (fun d => d.blockers.val.map (fun b => (b,d.attacker)))
        i.val _ x hi
      simp [hci,hbs,hatt]
    have hremain : Legal {g with combat} xs := by
      refine ⟨hnd.2,?_⟩
      intro y hy
      have hyold := hl.2 y (by simp [hy])
      have hyblocks : Action.Block y.1 y.2 ∈ CombatMenus.blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (seat g).board.val := by
        simpa [CombatAPI.blockMenu] using hyold
      obtain ⟨hel,hunused,htarget⟩ := (CombatMenus.block_mem _ _ _ _ _).mp hyblocks
      apply List.mem_append_left
      apply (CombatMenus.block_mem _ _ _ _ _).mpr
      refine ⟨by simpa only [DeploymentAPI.seat_at] using hel,?_,?_⟩
      · intro d hd hdb
        have hm : y.1 ∈ combat.val.flatMap (fun d => d.blockers.val) := List.mem_flatMap.mpr ⟨d,hd,hdb⟩
        have hm' := hflat.subset hm
        rcases List.mem_append.mp hm' with hm' | hm'
        · obtain ⟨e,he,hb⟩ := List.mem_flatMap.mp hm'
          exact hunused e he hb
        · have eq : y.1 = x.1 := by simpa using hm'
          exact hnd.1 (eq ▸ List.mem_map.mpr ⟨y,hy,rfl⟩)
      · have hm : y.2 ∈ g.combat.val.map Combat.attacker := by
          obtain ⟨e,he,hid⟩ := htarget
          exact List.mem_map.mpr ⟨e,he,hid⟩
        rw [← htargets] at hm
        exact List.mem_map.mp hm

    obtain ⟨last,tail⟩ := ih hs.2 hp point ho hremain
    exact ⟨last,.cons hr tail⟩

/-- Incremental block choices express exactly the legal complete mappings.
Several blockers may target the same attacker; each blocker is used once. -/
theorem choices {decks g} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none) (xs : List (U8 × U8)) :
    (∃ last, Prefix g xs last) ↔ Legal g xs := by
  constructor
  · rintro ⟨last,h⟩
    exact ⟨distinct hg hp point ho h,(sound hg hp point ho h).2.2.2.2⟩
  · intro hl; exact complete hg hp point ho xs hl

theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Block → g.priority_point = none → g.outcome = none → ∀ xs,
        (∃ last, Prefix g xs last) ↔ Legal g xs ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy past)
  rintro g ⟨initial,hi,history,hg⟩ hp point ho xs
  exact choices hg hp point ho xs

end BlockBatch
