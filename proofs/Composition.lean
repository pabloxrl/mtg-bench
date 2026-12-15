import InterfaceReplay
import InterfaceObserve
import OpeningExact

open Aeneas Aeneas.Std mtg_engine
namespace Composition
open InterfaceSafety DeploymentAPI OpeningActions

/-- Independent stage effects assembled into one exhaustive action relation.
No extracted transition is invoked by this specification. -/
def Effect (g : Game) (a : Action) (after : Game) : Prop :=
  match a with
  | .Keep => OpeningTransition.DeclarationEffect g false after ∧ OpeningExact.DeclarationRandomExact g false after
  | .Mulligan => OpeningTransition.DeclarationEffect g true after ∧ OpeningExact.DeclarationRandomExact g true after
  | .Bottom i => OpeningTransition.BottomEffect g i after
  | .PlayLand i => DeploymentAPI.Effect g i true [] after
  | .Cast i => ∃ ids, Mana.paymentSpec (seat g).board.val (seat g).hand.val[i.val]! = some ids ∧
      DeploymentAPI.Effect g i false ids after
  | .Pass => if g.phase = .Main1 then after = {g with phase := .Attack}
      else TurnCleanup.Effect {g with phase := .Cleanup} after
  | .Attack id => ∃ (n : Usize) (p : Permanent) (board : alloc.vec.Vec Permanent) (combat : alloc.vec.Vec Combat),
      n.val < (seat g).board.val.length ∧ (seat g).board.val[n.val]? = some p ∧ p.id = id ∧
      board.val = (seat g).board.val.set n.val {p with tapped := !Keywords.vigilance p.card.val} ∧
      combat.val = g.combat.val ++ [CombatAPI.newCombat id] ∧
      after = {g with seats := g.seats.set (OpeningTransition.actorIndex g.actor) {seat g with board}, combat}
  | .FinishAttacks => after = if g.combat.val = [] then {g with phase := .Main2}
      else {g with phase := .Block, actor := Foundation.other g.active}
  | .Block blocker attacker => ∃ (n : Usize) (c : Combat) (blockers : alloc.vec.Vec U8)
      (assigned : alloc.vec.Vec U16) (combat : alloc.vec.Vec Combat),
      n.val < g.combat.val.length ∧ g.combat.val[n.val]? = some c ∧ c.attacker = attacker ∧
      blockers.val = c.blockers.val ++ [blocker] ∧ assigned.val = c.assigned.val ++ [0#u16] ∧
      combat.val = g.combat.val.set n.val {c with blockers, assigned, blocked := true} ∧
      after = {g with combat}
  | .FinishBlocks => ∃ initial,
      initial.early_participants.val = g.combat.val.flatMap (AdvancedBegin.combatEarly g) ∧
      initial = {AdvancedGameDomain.prepare g with
        early_participants := initial.early_participants
        first_damage_step := !initial.early_participants.val.isEmpty} ∧
      AdvancedAdvance.Transition initial after
  | .Assign attacker blocker => ∃ (i k : Usize) (c : Combat) (v : U16),
      g.combat.val[i.val]? = some c ∧ c.attacker = attacker ∧
      c.blockers.val[k.val]? = some blocker ∧ k.val < c.assigned.val.length ∧
      v.val = c.assigned.val[k.val]!.val + 1 ∧
      AdvancedAdvance.Transition
        (AdvancedAllocationDomain.allocate g i c (c.assigned.set k v) c.assigned_player) after
  | .AssignPlayer attacker => ∃ (i : Usize) (c : Combat) (v : U16),
      g.combat.val[i.val]? = some c ∧ c.attacker = attacker ∧
      AdvancedTrample.permitted g c = true ∧ v.val = c.assigned_player.val + 1 ∧
      AdvancedAdvance.Transition (AdvancedAllocationDomain.allocate g i c c.assigned v) after
  | .Discard i => ∃ hand graveyard, hand.val = (seat g).hand.val.eraseIdx i.val ∧
      graveyard.val = (seat g).graveyard.val ++ [(seat g).hand.val[i.val]!] ∧
      TurnCleanup.Effect (TurnAPI.discarded g hand graveyard) after
  | .Concede => after = {g with outcome := some {winner := Foundation.other g.actor, reason := .Concession}}

theorem accepted_effect {decks g} (h : Domain decks g) (ho : g.outcome = none)
    (actions : List Action) (hm : InterfaceMenu.Menu g actions) (a : Action) (ha : a ∈ actions) :
    Game.apply g g.actor a ⦃ r => Effect g a r.2 ⦄ := by
  have hv := h.state
  have hh : (seat g).hand.length ≤ 40 := by
    simpa [seat_at,TurnCleanup.seatAt] using (TurnBounds.card_bounds hv).2 g.actor |>.1
  by_cases hc : a = .Concede
  · subst a
    apply WP.spec_mono (TurnOutcomes.concede hv.toInv ho)
    rintro ⟨result,r⟩ ⟨_,he⟩
    exact he
  unfold InterfaceMenu.Menu at hm
  simp only [ho,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hm
  cases hp : g.phase with
  | Mulligan =>
    have hop := h.opening (Or.inl hp) ho
    simp only [hp] at hm
    rw [hm] at ha
    have hk : a = .Keep ∨ a = .Mulligan := by
      split at ha <;> simp_all
    rcases hk with rfl | rfl
    · apply WP.spec_mono (OpeningExact.declaration_complete hop hp false (by simp))
      rintro ⟨result,r⟩ ⟨_,_,_,he,hx⟩; exact ⟨he,hx⟩
    · have hl : (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7 := by
        have hx : (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7 := by
          split at ha <;> simp_all
        cases hact : g.actor <;> simpa [TwoDeck.atPlayer,TwoDeck.player,OpeningRound.get,
          OpeningTransition.actorFin,OpeningTransition.actorIndex,hact] using hx
      apply WP.spec_mono (OpeningExact.declaration_complete hop hp true (by intros; exact hl))
      rintro ⟨result,r⟩ ⟨_,_,_,he,hx⟩; exact ⟨he,hx⟩
  | Bottom =>
    have hop := h.opening (Or.inr hp) ho
    simp only [hp] at hm
    rw [hm] at ha
    have hb : ∃ i : Usize, a = .Bottom i ∧ i.val < (seat g).hand.length := by
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha | ha
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp ha
        exact ⟨index i,he.symm,by rw [DeploymentMenus.index_nat i (by have := List.mem_range.mp hi; omega)]; exact List.mem_range.mp hi⟩
      · exact False.elim (hc ha)
    obtain ⟨i,rfl,hi⟩ := hb
    apply WP.spec_mono (OpeningAPI.bottom_valid hop hp i hi)
    rintro ⟨result,r⟩ ⟨_,_,_,he⟩; exact he
  | Main1 | Main2 =>
    have hphase : g.phase = .Main1 ∨ g.phase = .Main2 := by simp_all
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | PlayLand i =>
      have hx := (DeploymentMenus.play_mem g i (by simpa [seat_at] using hh)).mp ha
      obtain ⟨hi,⟨c,he,hl⟩,hland⟩ := hx
      have hec : (seat g).hand.val[i.val]! = c := by
        rw [← seat_at,List.getElem!_eq_getElem?_getD,he]; rfl
      apply WP.spec_mono (DeploymentInvariant.play_valid hv.toInv hphase ho i
        (by simpa [seat_at] using hi) (by simpa [hec] using hl) hland)
      rintro ⟨result,r⟩ ⟨_,_,he⟩
      exact he
    | Cast i =>
      have hx := (DeploymentMenus.cast_mem g i (by simpa [seat_at] using hh)).mp ha
      obtain ⟨hi,c,he,hl,hpay⟩ := hx
      have hec : (seat g).hand.val[i.val]! = c := by
        rw [← seat_at,List.getElem!_eq_getElem?_getD,he]; rfl
      have hactor := (DeploymentInvariant.domain hv.toInv hphase ho).actor
      have hpay' : Mana.Payable (seat g).board.val (seat g).hand.val[i.val]! := by
        simpa only [hec,← hactor,seat_at] using hpay
      apply WP.spec_mono (DeploymentInvariant.cast_valid hv.toInv hphase ho i
        (by simpa [seat_at] using hi) (by simpa [hec] using hl) hpay')
      rintro ⟨result,r⟩ ⟨_,_,ids,hpay,he⟩
      exact ⟨ids,hpay,he⟩
    | Pass =>
      first
      | apply WP.spec_mono (CombatInvariant.enter_attack g (DeploymentInvariant.domain hv.toInv (Or.inl hp) ho) hp)
        rintro ⟨result,r⟩ ⟨_,he⟩
        simpa [Effect,hp] using he
      | apply WP.spec_mono (TurnPass.pass_main2 hv hp ho)
        rintro ⟨result,r⟩ ⟨_,_,he⟩
        simpa [Effect,hp] using he
    | Concede => exact False.elim (hc rfl)
    | _ =>
      simp only [DeploymentMenus.menu,List.mem_append,List.mem_cons,List.mem_singleton,
        reduceCtorEq,List.not_mem_nil,or_false,false_or,DeploymentMenus.menuPrefix,List.mem_flatMap] at ha
      obtain ⟨i,_,hi⟩ := ha
      unfold DeploymentMenus.choices at hi
      split at hi <;> (try split_ifs at hi) <;> simp_all
  | Attack =>
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | Attack id =>
      apply WP.spec_mono (CombatAPI.attack g (CombatInvariant.attack_domain hv.toInv hp ho) id
        (CombatInvariant.combat_bound hv.toInv) ha)
      rintro ⟨result,r⟩ ⟨_,he⟩
      exact he
    | FinishAttacks =>
      apply WP.spec_mono (CombatAPI.finish_attacks g (CombatInvariant.attack_domain hv.toInv hp ho))
      rintro ⟨result,r⟩ ⟨_,he⟩
      exact he
    | _ => simp_all [CombatAPI.attackMenu,CombatMenus.attacks]
  | Block =>
    simp only [hp] at hm
    rw [hm] at ha
    cases a with
    | Block b a =>
      apply WP.spec_mono (CombatAPI.block g (CombatInvariant.block_domain hv.toInv hp ho) b a ha)
      rintro ⟨result,r⟩ ⟨_,he⟩
      exact he
    | FinishBlocks =>
      apply WP.spec_mono (AdvancedFinish.finish_blocks hv.toInv hp ho)
      rintro ⟨result,r⟩ ⟨_,initial,hs,hf,he,_⟩
      exact ⟨initial,hs,hf,he⟩
    | _ => simp_all [CombatAPI.blockMenu,CombatMenus.blocks,CombatMenus.blockChoices]
  | Damage =>
    simp only [hp] at hm
    cases a with
    | Assign attacker blocker =>
      apply WP.spec_mono (AdvancedAssignBlocker.assign hv.toInv hp ho attacker blocker actions hm ha)
      rintro ⟨result,r⟩ ⟨_,_,he⟩
      exact he
    | AssignPlayer attacker =>
      apply WP.spec_mono (AdvancedAssignPlayer.assign hv.toInv hp ho attacker actions hm ha)
      rintro ⟨result,r⟩ ⟨_,_,he⟩
      exact he
    | Concede => exact False.elim (hc rfl)
    | _ =>
      rcases hm with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩ <;>
        simp [AdvancedMenus.choices] at ha
  | Cleanup =>
    simp only [hp] at hm
    rw [hm] at ha
    simp only [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha | ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hn := List.mem_range.mp hi
      have hi' : (index i).val < (seat g).hand.length := by
        rw [DeploymentMenus.index_nat i (by omega)]; exact hn
      have hb := (TurnBounds.card_bounds hv).2
      apply WP.spec_mono (TurnAPI.discard g hp ho
        (fun p => (hb p).2.2.2) (fun p => (hb p).1) (fun p => (hb p).2.1)
        (by simpa [TurnCleanup.seatAt,seat_at] using (hb g.actor).2.2.1)
        (by have := (TurnBounds.turn_bound hv).2 ho; omega) (index i) hi')
      rintro ⟨result,r⟩ ⟨_,he⟩
      exact he
    · exact False.elim (hc ha)

/-- Typed rejection is a stutter. Accepted moves obey both the independent
menu/actor relation and the exact stage effect. -/
def Step (g : Game) (p : Player) (a : Action)
    (result : core.result.Result Unit errors.ActionError) (after : Game) : Prop :=
  (result = .Ok () ↔ InterfaceAPI.Legal g p a) ∧
  (∀ error, result = .Err error → after = g) ∧
  (result = .Ok () → Effect g a after)

theorem step_refines {decks g} (h : Domain decks g) (p : Player) (a : Action) :
    Game.apply g p a ⦃ r => Step g p a r.1 r.2 ∧ Domain decks r.2 ⦄ := by
  obtain ⟨r,hr,hapi⟩ := InterfaceClone.returns (InterfaceAPI.apply_exact h p a)
  have hinv := InterfaceAPI.preserves h p a
  rw [hr] at hinv ⊢
  simp only [WP.spec_ok] at hinv ⊢
  refine ⟨⟨hapi.1,hapi.2,?_⟩,hinv⟩
  intro hok
  obtain ⟨ho,hp,actions,hm,ha⟩ := hapi.1.mp hok
  subst p
  have he := accepted_effect h ho actions hm a ha
  simpa [hr] using he

/-- Finite histories retain every intermediate state and typed response. -/
inductive History : Game → List (Player × Action) → Game → Prop where
  | nil (g) : History g [] g
  | cons {g p a result middle xs last} : Step g p a result middle →
      History middle xs last → History g ((p,a)::xs) last

theorem history_refines {decks g} (h : Domain decks g) (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ last => History g xs last ∧ Domain decks last ⦄ := by
  induction xs generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro (History.nil g) h
  | cons x xs ih =>
    unfold InterfaceReplay.replay
    step with step_refines h x.1 x.2 as ⟨result,middle,he,hm⟩
    apply WP.spec_mono (ih hm)
    intro last hl
    exact ⟨History.cons he hl.1,hl.2⟩

/-- Exact initialized fields, including bookkeeping that a mere validity
predicate would not uniquely determine. -/
def InitialFields (g : Game) : Prop :=
  g.active = .One ∧ g.actor = .One ∧ g.phase = .Mulligan ∧ g.turn = 1#u16 ∧
  g.next_id = 0#u8 ∧ g.land_played = false ∧ g.combat.val = [] ∧
  g.kept = Array.repeat 2#usize false ∧ g.declarations = Array.repeat 2#usize none ∧
  g.mulligans = Array.repeat 2#usize 0#u8 ∧ g.bottom = Array.repeat 2#usize 0#u8 ∧
  g.outcome = none

def Initial (seed : U64) (decks : Array cards.Deck 2#usize) (g : Game) : Prop :=
  OpeningExact.InitialExact seed decks g ∧ InitialFields g ∧
    ∀ p, Opening.SeatOpening (TwoDeck.atPlayer decks p) (TwoDeck.atPlayer g.seats p)

theorem initial_fields (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => InitialFields g ⦄ := by
  unfold Game.new
  step
  step
  step
  step
  simp [InitialFields,alloc.vec.Vec.new]

theorem initial_refines (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Initial seed decks g ∧ Domain (OpeningRound.get decks) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (OpeningExact.initial_exact seed decks)
    (WP.spec_and (initial_fields seed decks)
      (WP.spec_and (Opening.game_new_spec seed decks) (InterfaceSafety.initialized seed decks))))
  intro g h
  exact ⟨⟨h.1,h.2.1,h.2.2.1.1⟩,h.2.2.2⟩

/-- Initialization plus every typed call, for all seeds and ordered deck pairs.
No invariant is supplied by the caller at any move. -/
theorem initialized_history (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ last =>
      ∃ initial, Initial seed decks initial ∧
        History initial xs last ∧ Domain (OpeningRound.get decks) last ⦄ := by
  step with initial_refines seed decks as ⟨g,hinitial,hg⟩
  apply WP.spec_mono (history_refines hg xs)
  intro last hl
  exact ⟨g,hinitial,hl⟩

/-- Observation specification uses only authorized fields and the independent
menu relation. Neither it nor History invokes the extracted observers. -/
def ObservationSpec (g : Game) (viewer : Player) (o : Observation) : Prop :=
  ∃ actions : alloc.vec.Vec Action,
    (if viewer = g.actor then InterfaceMenu.Menu g actions.val else actions.val = []) ∧
    o = InterfaceObserve.view g viewer actions

theorem observation_refines {decks g} (h : Domain decks g) (viewer : Player) :
    Game.observe g viewer ⦃ o => ObservationSpec g viewer o ⦄ := by
  rw [InterfaceObserve.exact_view]
  by_cases hv : viewer = g.actor
  · simp only [hv,↓reduceIte]
    step with InterfaceMenu.total h.state.toInv as ⟨actions,hm⟩
    exact ⟨actions,by simpa [hv] using hm,rfl⟩
  · simp only [hv,↓reduceIte,bind_ok,WP.spec_ok]
    exact ⟨_,by simp [hv,alloc.vec.Vec.new],rfl⟩

theorem initialized_observation (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) (viewer : Player) :
    (do let g ← Game.new seed decks
        let last ← InterfaceReplay.replay g xs
        let o ← Game.observe last viewer
        .ok (last,o)) ⦃ r =>
      (∃ initial, Initial seed decks initial ∧ History initial xs r.1) ∧
      Domain (OpeningRound.get decks) r.1 ∧ ObservationSpec r.1 viewer r.2 ⦄ := by
  step with initial_refines seed decks as ⟨g,hi,hg⟩
  step with history_refines hg xs as ⟨last,htrace,hlast⟩
  step with observation_refines hlast viewer as ⟨o,ho⟩
  exact ⟨⟨g,hi,htrace⟩,hlast,ho⟩

/-- Fork any state reached by a finite typed prefix. The extracted clone and
branch replay terminate; the retained original and sibling remain exactly the
prefix state, while every branch move refines the composed rules relation. -/
theorem initialized_isolation (seed : U64) (decks : Array cards.Deck 2#usize)
    (past branch : List (Player × Action)) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial past
        let original ← Game.Insts.CoreCloneClone.clone g
        let sibling ← Game.Insts.CoreCloneClone.clone g
        let copy ← Game.Insts.CoreCloneClone.clone g
        let changed ← InterfaceReplay.replay copy branch
        .ok (original,sibling,changed)) ⦃ r =>
      r.1 = r.2.1 ∧
      (∃ initial, Initial seed decks initial ∧ History initial past r.1) ∧
      History r.1 branch r.2.2 ∧
      Domain (OpeningRound.get decks) r.1 ∧
      Domain (OpeningRound.get decks) r.2.2 ⦄ := by
  step with initial_refines seed decks as ⟨initial,hi,hinit⟩
  step with history_refines hinit past as ⟨g,hpast,hg⟩
  simp only [InterfaceClone.game,bind_ok]
  step with history_refines hg branch as ⟨changed,hbranch,hchanged⟩
  exact ⟨⟨initial,hi,hpast⟩,hbranch,hg,hchanged⟩

/-- All public rules operations are available on every reachable state, including
states reached through rejected or post-terminal calls. The caller supplies only
seed, deck pair and finite history, not any internal proof precondition. -/
theorem initialized_api (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      (Game.legal_actions g ⦃ actions => InterfaceMenu.Menu g actions.val ⦄) ∧
      (∀ p a, Game.apply g p a ⦃ r => Step g p a r.1 r.2 ∧
        Domain (OpeningRound.get decks) r.2 ⦄) ∧
      (∀ viewer, Game.observe g viewer ⦃ o => ObservationSpec g viewer o ⦄) ∧
      Game.impl.actor g = .ok g.actor ∧ Game.impl.outcome g = .ok g.outcome ⦄ := by
  apply WP.spec_mono (initialized_history seed decks xs)
  rintro g ⟨initial,hi,hh,hg⟩
  exact ⟨InterfaceMenu.total hg.state.toInv,step_refines hg,observation_refines hg,rfl,rfl⟩

/-- Current observations depend only on authorized information even when the
two states come from different supported deck pairs, seeds and histories. -/
theorem initialized_information (seed seed' : U64)
    (decks decks' : Array cards.Deck 2#usize) (xs ys : List (Player × Action)) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial xs
        let initial' ← Game.new seed' decks'
        let other ← InterfaceReplay.replay initial' ys
        .ok (g,other)) ⦃ r =>
      ∀ viewer, InterfaceInformation.Same viewer r.1 r.2 →
        Game.observe r.1 viewer = Game.observe r.2 viewer ⦄ := by
  step with initial_refines seed decks as ⟨initial,hi,hinit⟩
  step with history_refines hinit xs as ⟨g,hh,hg⟩
  step with initial_refines seed' decks' as ⟨initial',hi',hinit'⟩
  step with history_refines hinit' ys as ⟨other,hh',ho⟩
  intro viewer hs
  exact InterfaceObserve.noninterference hs hg.state.toInv ho.state.toInv

end Composition
