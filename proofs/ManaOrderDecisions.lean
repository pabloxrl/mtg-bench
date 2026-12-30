import ManaOrderCombatState
import ActivatedAllocationPlan

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderDecisions
open ManaObservation ManaOrder

theorem index_unique {α β} {xs : List α} {i j : Nat} {a b : α} (key : α → β)
    (hn : (xs.map key).Nodup) (hi : xs[i]? = some a) (hj : xs[j]? = some b)
    (he : key a = key b) : i = j := by
  obtain ⟨hib,hiv⟩ := List.getElem_of_getElem? hi
  obtain ⟨hjb,hjv⟩ := List.getElem_of_getElem? hj
  apply hn.getElem_inj_iff.mp
  rw [List.getElem_map,List.getElem_map,hiv,hjv]
  exact he
  all_goals first | simpa using hib | simpa using hjb

theorem combat_index {decks g} (h : ActivatedGlobal.Live decks g) {i j : Nat} {c d : Combat}
    (hi : g.combat.val[i]? = some c) (hj : g.combat.val[j]? = some d)
    (he : c.attacker = d.attacker) : i = j := by
  have hn : (g.combat.val.map (fun x => x.attacker.val)).Nodup := by
    simpa [TwoDeck.combat,List.map_map,Function.comp_def] using h.state.live.combat.combat.attackers
  exact index_unique (fun c : Combat => c.attacker.val) hn hi hj (congrArg UScalar.val he)

theorem board_index {decks g h} (e : State g h) (hg : ActivatedGlobal.Live decks g)
    (p : Player) {i j : Nat} {a b : Permanent}
    (hi : (ManaGame.boardAt g p)[i]? = some a) (hj : (ManaGame.boardAt h p)[j]? = some b)
    (he : a.id = b.id) : i = j ∧ permanent a = permanent b := by
  have fresh := hg.state.live.combat.turn.state.core.structural.identities
  have hn : ((TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.val.map (fun q => q.id.val)).Nodup := by
    have both := List.nodup_append.mp fresh.unique
    cases p
    · exact both.1
    · exact both.2.1
  have hn' : ((board (ManaGame.boardAt g p)).map (fun q => q.id.val)).Nodup := by
    simpa only [board,List.map_map,Function.comp_def,ManaObservation.id,TwoDeck.abstract,TwoDeck.seat,TwoDeck.permanent,
      ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt] using hn
  have hai : (board (ManaGame.boardAt g p))[i]? = some (permanent a) := by
    simp only [board,List.getElem?_map,hi,Option.map_some]
  have hbj : (board (ManaGame.boardAt g p))[j]? = some (permanent b) := by
    rw [(e.boards p).1]
    simp only [board,List.getElem?_map,hj,Option.map_some]
  have hij := index_unique (fun q : Permanent => q.id.val) hn' hai hbj
    (by simpa only [ManaObservation.id] using congrArg UScalar.val he)
  exact ⟨hij,Option.some.inj (hai.symm.trans (hij ▸ hbj))⟩

theorem tapped_permanent (p : Permanent) :
    permanent {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance} =
      {permanent p with tapped := if ManaGame.land p then false else !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance} := by
  unfold permanent
  have he : ManaGame.land {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance} = ManaGame.land p := rfl
  rw [he]
  split <;> rfl

theorem tapped_equal {p q : Permanent} (he : permanent p = permanent q) :
    permanent {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance} = permanent {q with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic q) q.temporary.grants).vigilance} := by
  have hc : ManaGame.land p = ManaGame.land q := by
    have hl := congrArg ManaGame.land he
    simpa only [land_flag] using hl
  have hcard : p.card = q.card := by
    have hec := congrArg Permanent.card he
    simpa only [ManaObservation.card] using hec
  have temp : p.temporary = q.temporary := by simpa only [temporary] using congrArg Permanent.temporary he
  have keywords : PermanentKeywords.intrinsic p = PermanentKeywords.intrinsic q := by
    simpa only [ManaView.projected_keywords] using congrArg PermanentKeywords.intrinsic he
  rw [tapped_permanent,tapped_permanent,he,hc,keywords,temp]

theorem next {g h} (e : State g h) (i : Option Usize) (hi : CombatPending.Next g i) :
    CombatPending.Next h i := by
  have hd : ∀ c, CombatPending.Pending g c ↔ CombatPending.Pending h c := by
    intro c
    have he := ManaOrder.power (e.boards g.active) c.attacker
    unfold CombatPending.Pending
    change (_ ∧ _ < ManaObservation.power (ManaGame.boardAt g g.active) c.attacker ∧ _) ↔
      (_ ∧ _ < ManaObservation.power (ManaGame.boardAt h h.active) c.attacker ∧ _)
    have elig := eligible_equal e c
    change (∃ p ∈ CombatPending.board g, _) ↔ (∃ p ∈ CombatPending.board h, _) at elig
    rw [elig,← e.active,he]
  cases i with
  | none =>
    intro c hc hp
    exact hi c (by simpa [e.combat] using hc) ((hd c).mpr hp)
  | some i =>
    obtain ⟨hbnd,c,hc,hp,hfirst⟩ := hi
    refine ⟨by simpa [e.combat] using hbnd,c,by simpa [e.combat] using hc,(hd c).mp hp,?_⟩
    intro j hj d he hp
    exact hfirst j hj d (by simpa [e.combat] using he) ((hd d).mpr hp)

theorem advance {g h a b} (e : State g h)
    (ha : CombatFinish.Advance g a) (hb : CombatFinish.Advance h b) : State a b := by
  cases ha <;> cases hb
  all_goals try exact e
  all_goals try
    have hn := ManaOrderCombatState.next_unique ((ManaOrderCombatState.next e _).mp ‹AdvancedPending.Next g _›) ‹AdvancedPending.Next h _›
    contradiction
  all_goals
    have er := ManaOrderResolution.resolution e ‹AdvancedResolve.Effect g _› ‹AdvancedResolve.Effect h _›
  all_goals try exact ManaOrderCombatState.finished er
  all_goals try
    exfalso
    first
    | exact ‹_ ≠ none› (er.outcome.trans ‹_ = none›)
    | exact ‹_ ≠ none› (er.outcome.symm.trans ‹_ = none›)
  all_goals try
    exfalso
    exact Bool.false_ne_true ((by assumption : _ = false).symm.trans (er.first_step.trans (by assumption)))
  all_goals try
    exfalso
    exact Bool.false_ne_true ((by assumption : _ = false).symm.trans (er.first_step.symm.trans (by assumption)))
  all_goals
    apply ManaOrderBoundary.opened
    apply ManaOrderCombatState.pruned er
    all_goals exact ⟨by assumption,by assumption⟩

theorem finish_blocks {g h a b} (e : State g h)
    (ha : Composition.Effect g .FinishBlocks a) (hb : Composition.Effect h .FinishBlocks b) : State a b := by
  rw [ha,hb]
  exact ManaOrderBoundary.opened e .AfterBlockers

theorem block {decks g h a b blocker attacker} (e : State g h) (hg : ActivatedGlobal.Live decks g)
    (ha : Composition.Effect g (.Block blocker attacker) a)
    (hb : Composition.Effect h (.Block blocker attacker) b) : State a b := by
  obtain ⟨i,c,bs,assigned,combat,hi,hic,hatt,hbs,has,hcombat,rfl⟩ := ha
  obtain ⟨j,d,bs',assigned',combat',hj,hjd,hatt',hbs',has',hcombat',rfl⟩ := hb
  have hjd' : g.combat.val[j.val]? = some d := by rw [e.combat]; exact hjd
  have hij := combat_index hg hic hjd' (hatt.trans hatt'.symm)
  have heij : i = j := UScalar.eq_of_val_eq hij
  subst j
  have hcd : c = d := Option.some.inj (hic.symm.trans hjd')
  subst d
  have hbe : bs = bs' := by apply alloc.vec.Vec.ext; rw [hbs,hbs']
  have hae : assigned = assigned' := by apply alloc.vec.Vec.ext; rw [has,has']
  have hce : combat = combat' := by
    apply alloc.vec.Vec.ext
    rw [hcombat,hcombat',hbe,hae,e.combat]
  exact {e with combat := hce}

theorem assign {decks g h a b attacker blocker} (e : State g h) (hg : ActivatedGlobal.Live decks g)
    (ha : Composition.Effect g (.Assign attacker blocker) a)
    (hb : Composition.Effect h (.Assign attacker blocker) b) : State a b := by
  obtain ⟨i,k,c,v,hic,hatt,hkc,hk,hv,ha⟩ := ha
  obtain ⟨j,l,d,w,hjd,hatt',hld,hl,hw,hb⟩ := hb
  have hjd' : g.combat.val[j.val]? = some d := by rw [e.combat]; exact hjd
  have hij := combat_index hg hic hjd' (hatt.trans hatt'.symm)
  have heij : i = j := UScalar.eq_of_val_eq hij
  subst j
  have hcd : c = d := Option.some.inj (hic.symm.trans hjd')
  subst d
  have hkl := index_unique (fun x : U8 => x) (by
    simpa using ActivatedAllocationPlan.blockers_nodup g hg.state.live.combat.combat c (List.mem_of_getElem? hic)) hkc hld rfl
  have hekl : k = l := UScalar.eq_of_val_eq hkl
  subst l
  have hvw : v = w := UScalar.eq_of_val_eq (hv.trans hw.symm)
  subst w
  apply advance _ ha hb
  exact {e with combat := by simp only [AdvancedAllocationDomain.allocate,e.combat]}

theorem assign_player {decks g h a b attacker} (e : State g h) (hg : ActivatedGlobal.Live decks g)
    (ha : Composition.Effect g (.AssignPlayer attacker) a)
    (hb : Composition.Effect h (.AssignPlayer attacker) b) : State a b := by
  obtain ⟨i,c,v,hic,hatt,hpermit,hv,ha⟩ := ha
  obtain ⟨j,d,w,hjd,hatt',hpermit',hw,hb⟩ := hb
  have hjd' : g.combat.val[j.val]? = some d := by rw [e.combat]; exact hjd
  have hij := combat_index hg hic hjd' (hatt.trans hatt'.symm)
  have heij : i = j := UScalar.eq_of_val_eq hij
  subst j
  have hcd : c = d := Option.some.inj (hic.symm.trans hjd')
  subst d
  have hvw : v = w := UScalar.eq_of_val_eq (hv.trans hw.symm)
  subst w
  apply advance _ ha hb
  exact {e with combat := by simp only [AdvancedAllocationDomain.allocate,e.combat]}

theorem board_update {g h} (e : State g h) (ba bb : alloc.vec.Vec Permanent)
    (ca cb : alloc.vec.Vec Combat) (he : Covers ba.val bb.val) (hc : ca = cb)
    (colors : ManaColorOrder.Covers ba.val bb.val) :
    State {g with seats := g.seats.set (OpeningTransition.actorIndex g.actor) {DeploymentAPI.seat g with board := ba},combat := ca}
      {h with seats := h.seats.set (OpeningTransition.actorIndex h.actor) {DeploymentAPI.seat h with board := bb},combat := cb} := by
  constructor
  · exact e.actor
  · exact e.active
  · exact e.turn
  · exact e.phase
  · exact e.rng
  · exact e.nextId
  · exact e.land
  · exact hc
  · exact e.kept
  · exact e.declarations
  · exact e.mulligans
  · exact e.bottom
  · exact e.outcome
  all_goals try exact e.first_step
  all_goals try exact e.early
  all_goals try exact e.priority_point
  all_goals try exact e.priority
  all_goals try exact e.mana
  all_goals try exact e.stack
  all_goals try exact e.triggers
  all_goals
    intro p
    have hl := e.life p
    have hh := e.hand p
    have hlib := e.library p
    have hgrave := e.graveyard p
    have hb := e.boards p
    have colors_before := e.colors p
    have ha := e.actor
    cases hgactor : g.actor <;> cases hhactor : h.actor <;> cases p <;>
      simp_all [TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,TwoDeck.player,TwoDeck.atPlayer,
        OpeningTransition.actorIndex,Array.set_val_eq,DeploymentAPI.seat,
        OpeningRound.get,OpeningTransition.actorFin,Covers]

theorem attacking_nonland {decks g} {id : U8} {i : Nat} {p : Permanent} (domain : ActivatedGlobal.Live decks g)
    (lookup : (DeploymentAPI.seat g).board.val[i]? = some p) (identity : p.id = id)
    (menu : Action.Attack id ∈ CombatAPI.attackMenu g) : ¬TwoDeck.land p.card.val := by
  have offered : Action.Attack id ∈ CombatMenus.attacks g.combat.val (DeploymentAPI.seat g).board.val := by
    simpa [CombatAPI.attackMenu] using menu
  obtain ⟨a,member,identity',nonland,_⟩ := (CombatMenus.attack_mem _ _ _).mp offered
  have equal : p = a := InteractionIdentity.board_unique g domain.state.live.combat.turn.state.core.structural.identities g.actor p
    (by simpa only [DeploymentAPI.seat_at] using List.mem_of_getElem? lookup) a (by simpa only [DeploymentAPI.seat_at] using member) (identity.trans identity'.symm)
  have physical : a.token = none := by
    have mem : a ∈ (DeploymentAPI.seat g).board.val := member
    have plain := domain.state.live.combat.turn.state.core.plain.1
    cases actor : g.actor
    · apply plain 0 a; simpa [DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,actor] using mem
    · apply plain 1 a; simpa [DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,actor] using mem
  simpa only [equal,TwoDeck.land,physical,Option.isSome_none,Bool.false_eq_true,false_or] using nonland

theorem attack {decks decks' g h a b attacker} (e : State g h)
    (hg : ActivatedGlobal.Live decks g) (hh : ActivatedGlobal.Live decks' h)
    (hmg : Action.Attack attacker ∈ CombatAPI.attackMenu g)
    (hmh : Action.Attack attacker ∈ CombatAPI.attackMenu h)
    (ha : Composition.Effect g (.Attack attacker) a)
    (hb : Composition.Effect h (.Attack attacker) b) : State a b := by
  have hca := ManaGame.attacked hg.state.live.combat.turn.state.core hmg ha
  have hcb := ManaGame.attacked hh.state.live.combat.turn.state.core hmh hb
  obtain ⟨i,p,ba,ca,hi,hip,hpid,hba,hca',rfl⟩ := ha
  obtain ⟨j,q,bb,cb,hj,hjq,hqid,hbb,hcb',rfl⟩ := hb
  have hlookg : (ManaGame.boardAt g g.actor)[i.val]? = some p := by
    simpa [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,DeploymentAPI.seat_at] using hip
  have hlookh : (ManaGame.boardAt h g.actor)[j.val]? = some q := by
    rw [e.actor]
    simpa [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,DeploymentAPI.seat_at] using hjq
  obtain ⟨hij,hpq⟩ := board_index e hg g.actor hlookg hlookh (hpid.trans hqid.symm)
  have heij : i = j := UScalar.eq_of_val_eq hij
  subst j
  have hraw : board (DeploymentAPI.seat g).board.val = board (DeploymentAPI.seat h).board.val :=
    (ManaOrderTransport.seat_boards e).1
  have hreadyg : ManaGame.ready ba.val = ManaGame.ready (DeploymentAPI.seat g).board.val := by
    have he := (hca g.actor).2
    cases hact : g.actor <;>
      simpa [TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.player,TwoDeck.atPlayer,Array.set_val_eq,
        DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorIndex,OpeningTransition.actorFin,hact] using he
  have hreadyh : ManaGame.ready bb.val = ManaGame.ready (DeploymentAPI.seat h).board.val := by
    have he := (hcb h.actor).2
    cases hact : h.actor <;>
      simpa [TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.player,TwoDeck.atPlayer,Array.set_val_eq,
        DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorIndex,OpeningTransition.actorFin,hact] using he
  apply board_update e ba bb ca cb
  · constructor
    · rw [hba,hbb]
      simp only [board,List.map_set]
      rw [tapped_equal hpq]
      exact congrArg (fun xs => xs.set i.val (permanent {q with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic q) q.temporary.grants).vigilance})) hraw
    · rw [hreadyg,hreadyh]
      exact (ManaOrderTransport.seat_boards e).2
  · apply alloc.vec.Vec.ext
    rw [hca',hcb',e.combat]
  · have left := ManaColorObservation.retapped _ _ p (!(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance) hip (attacking_nonland hg hip hpid hmg)
    have right := ManaColorObservation.retapped _ _ q (!(SpellCharacteristics.grants (PermanentKeywords.intrinsic q) q.temporary.grants).vigilance) hjq (attacking_nonland hh hjq hqid hmh)
    rw [← hba] at left
    rw [← hbb] at right
    have before : ManaColorOrder.Covers (DeploymentAPI.seat g).board.val (DeploymentAPI.seat h).board.val := by
      have colors := e.colors g.actor
      have actor := e.actor
      cases ga : g.actor <;> cases hb : h.actor <;>
        simp_all [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,DeploymentAPI.seat,
          OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player]
    constructor
    · rw [left.1,right.1]; exact before.1
    · intro color; rw [left.2 color,right.2 color]; exact before.2 color

end ManaOrderDecisions
