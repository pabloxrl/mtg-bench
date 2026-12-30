import ReachableDecisions
import InteractionDecisionPhase

open Aeneas Aeneas.Std mtg_engine
namespace Substeps

/-- Incremental choices within a declaration/allocation, excluding its explicit
finish boundary. These do not grant the opponent a priority window. -/
def Micro : Action → Prop
  | .Attack _ | .Block _ _ | .Assign _ _ | .AssignPlayer _ => True
  | _ => False

def AllocationOwner (g : Game) : Action → Prop
  | .Assign _ _ | .AssignPlayer _ => g.actor = g.active
  | _ => True

theorem effect_owner {g a after} (hm : Micro a) (actor : AllocationOwner g a)
    (h : Composition.Effect g a after) :
    after.actor = g.actor ∧ after.active = g.active ∧ after.turn = g.turn ∧ after.rng = g.rng := by
  cases a <;> simp only [Micro] at hm
  all_goals try contradiction
  case Attack id =>
    obtain ⟨n,p,board,combat,hn,hp,hid,hb,hc,rfl⟩ := h
    exact ⟨rfl,rfl,rfl,rfl⟩
  case Block b a =>
    obtain ⟨n,c,blockers,assigned,combat,hn,hc,hid,hb,has,hcomb,rfl⟩ := h
    exact ⟨rfl,rfl,rfl,rfl⟩
  case Assign attacker blocker =>
    obtain ⟨i,k,c,v,hc,ha,hb,hk,hv,hadvance⟩ := h
    have hc := AdvancedFrame.control hadvance actor
    exact hc
  case AssignPlayer attacker =>
    obtain ⟨i,c,v,hc,ha,hpermit,hv,hadvance⟩ := h
    have hc := AdvancedFrame.control hadvance actor
    exact hc

/-- Successful micro choices and rejected attempts preserve the decision owner;
the actual boundary actions are deliberately absent from Micro. -/
theorem owner {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (a : Action)
    (hm : Micro a) :
    Game.apply g p a ⦃ r => r.2.actor = g.actor ∧ r.2.active = g.active ∧
      r.2.turn = g.turn ∧ r.2.rng = g.rng ⦄ := by
  apply WP.spec_mono (Composition.step_refines h p a)
  intro r hr
  cases he : r.1 with
  | Ok u =>
    cases u
    obtain ⟨live,owner,actions,menu,member⟩ := hr.1.1.mp he
    have actor : AllocationOwner g a := by
      cases a <;> try trivial
      all_goals
        have closed := InteractionDecisionPhase.closed h (by trivial) menu member
        exact InteractionDecisionPhase.damage_actor (h live) closed.2 closed.1
    exact effect_owner hm actor (hr.1.2.2 he)
  | Err error => rw [hr.1.2.1 error he]; exact ⟨rfl,rfl,rfl,rfl⟩

theorem replay_owner {decks g} (h : InterfaceSafety.Domain decks g)
    (xs : List (Player × Action)) (hm : ∀ x ∈ xs, Micro x.2) :
    InterfaceReplay.replay g xs ⦃ r => InterfaceSafety.Domain decks r ∧
      r.actor = g.actor ∧ r.active = g.active ∧ r.turn = g.turn ∧ r.rng = g.rng ⦄ := by
  induction xs generalizing g with
  | nil => simp only [InterfaceReplay.replay,WP.spec_ok]; exact ⟨h,True.intro,True.intro,True.intro,True.intro⟩
  | cons x xs ih =>
    unfold InterfaceReplay.replay
    step with WP.spec_and (Composition.step_refines h x.1 x.2)
      (owner h x.1 x.2 (hm x (by simp))) as ⟨result,mid,hs,hd,ha,hact,ht,hrng⟩
    apply WP.spec_mono (ih hd (by intro y hy; exact hm y (by simp [hy])))
    rintro r ⟨hr,ha',hact',ht',hrng'⟩
    exact ⟨hr,ha'.trans ha,hact'.trans hact,ht'.trans ht,hrng'.trans hrng⟩

/-- Out-of-owner attempts are rejected atomically, even between incremental
choices. This includes concession under the declared deciding-player API. -/
theorem exclusive {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (a : Action)
    (hp : p ≠ g.actor) :
    Game.apply g p a ⦃ r => ∃ error, r.1 = .Err error ∧ r.2 = g ⦄ := by
  apply WP.spec_mono (Composition.step_refines h p a)
  intro r hr
  cases he : r.1 with
  | Ok u =>
    cases u
    exact False.elim (hp (hr.1.1.mp he).2.1)
  | Err error => exact ⟨error,rfl,hr.1.2.1 error he⟩

/-- Initialization supplies the invariant for all prefixes. No opponent can
intervene during a finite batch of declaration/allocation micro choices. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past micro : List (Player × Action)) (hm : ∀ x ∈ micro, Micro x.2) :
    (do let initial ← Game.new seed decks
        let before ← InterfaceReplay.replay initial past
        let after ← InterfaceReplay.replay before micro
        .ok (before,after)) ⦃ r =>
      r.2.actor = r.1.actor ∧ r.2.active = r.1.active ∧ r.2.turn = r.1.turn ∧ r.2.rng = r.1.rng ∧
      ∀ p a, p ≠ r.1.actor → Game.apply r.2 p a ⦃ result =>
        ∃ error, result.1 = .Err error ∧ result.2 = r.2 ⦄ ⦄ := by
  step with Composition.initial_refines seed decks legacy as ⟨initial,hi,hinit⟩
  step with Composition.history_refines hinit past as ⟨before,hpast,hbefore⟩
  step with replay_owner hbefore micro hm as ⟨after,hafter,ha,hact,ht,hrng⟩
  refine ⟨ha,hact,ht,hrng,?_⟩
  intro p a hp
  exact exclusive hafter p a (by simpa only [ha] using hp)

end Substeps
