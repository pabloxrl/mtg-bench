import Composition
import CombatAttackComplete

open Aeneas Aeneas.Std mtg_engine
namespace AttackBatch
open DeploymentAPI CombatAttackComplete

inductive Prefix : Game → List U8 → Game → Prop where
  | nil (g) : Prefix g [] g
  | cons {g id middle ids last} : Game.apply g g.actor (.Attack id) = .ok (.Ok (),middle) →
      Prefix middle ids last → Prefix g (id::ids) last

theorem eligible_set {ps : List Permanent} {n : Nat} {p q : Permanent}
    (hq : q ∈ ps.set n {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance}) (hne : q.id ≠ p.id) : q ∈ ps := by
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hq
  have hb : j < ps.length := by simpa using hj
  rw [List.getElem_set] at he
  split at he
  · subst q; exact False.elim (hne rfl)
  · exact he ▸ List.getElem_mem hb

theorem effect_eligible {g id middle} (h : Composition.Effect g (.Attack id) middle)
    {ids} (he : EligibleIDs middle ids) : EligibleIDs g ids := by
  obtain ⟨n,p,board,combat,hn,hp,hid,hb,hc,rfl⟩ := h
  intro next hi
  obtain ⟨q,hq,hqid,hl,ht,hs,hfresh⟩ := he next hi
  rw [updated_seat,hb] at hq
  have fresh : q.id ∉ g.combat.val.map Combat.attacker ∧ q.id ≠ id := by
    simpa [hc,List.map_append,CombatAPI.newCombat] using hfresh
  exact ⟨q,eligible_set hq (by simpa [hid] using fresh.2),hqid,hl,ht,hs,fresh.1⟩

theorem sound {decks g ids last} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none) (h : Prefix g ids last) :
    InterfaceSafety.Domain decks last ∧ last.phase = .Attack ∧ last.outcome = none ∧
    last.combat.val.map Combat.attacker = g.combat.val.map Combat.attacker ++ ids ∧
    EligibleIDs g ids := by
  induction h with
  | nil g => exact ⟨hg,hp,ho,by simp,by intro id hi; simp at hi⟩
  | @cons g id middle ids last hr tail ih =>
    have hs := Composition.step_refines hg g.actor (.Attack id)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    have effect := hs.1.2.2 rfl
    have phase : middle.phase = .Attack ∧ middle.outcome = none := by
      obtain ⟨n,p,board,combat,hn,hp',hid,hb,hc,rfl⟩ := effect
      exact ⟨hp,ho⟩
    have nextPoint : middle.priority_point = none := by
      obtain ⟨n,p,board,combat,hn,hp',hid,hb,hc,rfl⟩ := effect
      exact point
    obtain ⟨hl,hlp,hlo,hcombat,hel⟩ := ih hs.2 phase.1 nextPoint phase.2
    have first : EligibleIDs g [id] := by
      obtain ⟨_,_,actions,hm,ha⟩ := hs.1.1.mp rfl
      have hm' : actions = CombatAPI.attackMenu g := by simpa [InterfaceMenu.Menu,ho,hp,point] using hm
      rw [hm'] at ha
      have ha' : Action.Attack id ∈ CombatMenus.attacks g.combat.val (seat g).board.val := by
        simpa [CombatAPI.attackMenu] using ha
      intro x hx
      have hx' : x = id := by simpa using hx
      subst x
      obtain ⟨p,hp,id,land,tap,sick,fresh⟩ := (CombatMenus.attack_mem _ _ _).mp ha'
      have physical : p.token = none := by
        have plain := (hg ho).state.live.combat.turn.state.core.plain.1
        cases actor : g.actor
        · exact plain 0 p (by simpa [seat,OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,actor] using hp)
        · exact plain 1 p (by simpa [seat,OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,actor] using hp)
      exact ⟨p,hp,id,by simpa [physical] using land,tap,
        by simpa [PermanentKeywords.intrinsic,physical] using sick,fresh⟩
    refine ⟨hl,hlp,hlo,?_,?_⟩
    · obtain ⟨n,p,board,combat,hn,hp',hid,hb,hc,rfl⟩ := effect
      simpa [hc,List.map_append,CombatAPI.newCombat,List.append_assoc] using hcombat
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x; exact first id (by simp)
      · exact effect_eligible effect hel x hx

theorem distinct {decks g ids last} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none) (h : Prefix g ids last) : ids.Nodup := by
  obtain ⟨hl,_,hlo,he,_⟩ := sound hg hp point ho h
  have hn : (last.combat.val.map (fun x => x.attacker.val)).Nodup := by
    simpa [TwoDeck.combat,List.map_map,Function.comp_def] using (hl hlo).state.live.combat.combat.attackers
  have hn' : (last.combat.val.map Combat.attacker).Nodup := by
    apply List.Nodup.of_map (f := fun x : U8 => x.val)
    simpa [List.map_map,Function.comp_def] using hn
  rw [he] at hn'
  exact (List.nodup_append.mp hn').2.1

theorem complete {decks g} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none)
    (ids : List U8) (hn : ids.Nodup) (he : EligibleIDs g ids) :
    ∃ last, Prefix g ids last := by
  induction ids generalizing g with
  | nil => exact ⟨g,.nil g⟩
  | cons id ids ih =>
    have hnd := List.nodup_cons.mp hn
    have hel := he id (by simp)
    have hlegal : Action.Attack id ∈ CombatAPI.attackMenu g := by
      apply List.mem_append_left
      apply (CombatMenus.attack_mem _ _ _).mpr
      obtain ⟨p,hp,id,land,tap,sick,fresh⟩ := hel
      have physical : p.token = none := by
        have plain := (hg ho).state.live.combat.turn.state.core.plain.1
        cases actor : g.actor
        · exact plain 0 p (by simpa [seat,OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,actor] using hp)
        · exact plain 1 p (by simpa [seat,OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,actor] using hp)
      exact ⟨p,by simpa [DeploymentAPI.seat_at] using hp,id,by simpa [physical] using land,tap,
        by simpa [PermanentKeywords.intrinsic,physical] using sick,by simpa using fresh⟩
    obtain ⟨⟨result,middle⟩,hr,hok,hinv⟩ := InterfaceClone.returns
      (ActivatedGlobalDeclarations.attack decks g (hg ho) ho hp point id hlegal)
    dsimp only at hok
    rw [hok] at hr
    have hs := Composition.step_refines hg g.actor (.Attack id)
    rw [hr] at hs
    simp only [WP.spec_ok] at hs
    have effect := hs.1.2.2 rfl
    obtain ⟨n,p,board,combat,hnb,hlookup,hid,hboard,hcombat,rfl⟩ := effect
    have hremain : EligibleIDs
        {g with seats := g.seats.set (OpeningTransition.actorIndex g.actor) {seat g with board},combat} ids := by
      intro next hnext
      obtain ⟨q,hq,hqid,hland,ht,hsk,hfresh⟩ := he next (by simp [hnext])
      refine ⟨q,?_,hqid,hland,ht,hsk,?_⟩
      · rw [updated_seat,hboard]
        apply set_preserves _ n.val p _ q hlookup hq
        intro eq
        have heq : next = id := hqid.symm.trans ((congrArg Permanent.id eq).trans hid)
        exact hnd.1 (heq ▸ hnext)
      · have hne : next ≠ id := by intro eq; exact hnd.1 (eq ▸ hnext)
        simpa [hcombat,List.map_append,CombatAPI.newCombat,hqid,hne] using hfresh
    obtain ⟨last,tail⟩ := ih hs.2 hp point ho hnd.2 hremain
    exact ⟨last,.cons hr tail⟩

/-- Exact choice-language equivalence, including empty declarations and every
ordering. No duplicate or initially ineligible attacker can be introduced by
incremental calls; every allowed complete set has a successful realization. -/
theorem choices {decks g} (hg : InterfaceSafety.Domain decks g)
    (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none) (ids : List U8) :
    (∃ last, Prefix g ids last) ↔ ids.Nodup ∧ EligibleIDs g ids := by
  constructor
  · rintro ⟨last,h⟩
    exact ⟨distinct hg hp point ho h,(sound hg hp point ho h).2.2.2.2⟩
  · rintro ⟨hn,he⟩; exact complete hg hp point ho ids hn he

/-- The state invariant is established by the actual constructor and preserved
through any earlier history, including rejected calls and either deck mirror. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial past) ⦃ g =>
      g.phase = .Attack → g.priority_point = none → g.outcome = none → ∀ ids,
        (∃ last, Prefix g ids last) ↔ ids.Nodup ∧ EligibleIDs g ids ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy past)
  rintro g ⟨initial,hi,history,hg⟩ hp point ho ids
  exact choices hg hp point ho ids

end AttackBatch
