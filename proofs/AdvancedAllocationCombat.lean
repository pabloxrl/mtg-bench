import AdvancedAllocationComplete
import InteractionEndCombatReach
import InteractionResumeCombatReach

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationTargets
open CombatReach

theorem bounded_succ {transition n g P} (h : Bounded transition n g P) :
    Bounded transition (n+1) g P := by
  induction n generalizing g with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with h | ⟨a,ha⟩
    · exact Or.inl h
    · refine Or.inr ⟨a,WP.spec_mono ha ?_⟩
      rintro ⟨result,r⟩ ⟨hok,hr⟩
      exact ⟨hok,ih hr⟩

theorem bounded_add {transition n g P} (h : Bounded transition n g P) (m : Nat) :
    Bounded transition (n+m) g P := by
  induction m with
  | zero => simpa using h
  | succ m ih => exact bounded_succ ih

theorem bounded_bind {transition n m g P Q} (h : Bounded transition n g P)
    (hnext : ∀ r, P r → Bounded transition m r Q) : Bounded transition (n+m) g Q := by
  induction n generalizing g with
  | zero => simpa using hnext g h
  | succ n ih =>
    rcases h with h | ⟨a,ha⟩
    · simpa only [Nat.add_comm] using bounded_add (hnext g h) (n+1)
    · rw [Nat.succ_add]
      refine Or.inr ⟨a,WP.spec_mono ha ?_⟩
      rintro ⟨result,r⟩ ⟨hok,hr⟩
      exact ⟨hok,ih hr⟩

/-- A new normal-step target is supplied only for a valid, surviving, reset
    boundary. Its legality is a choice constraint, not a game-state assumption. -/
def NormalPlan (decks : TwoDeck.Player → cards.Deck) (plan : Game → Target) : Prop :=
  ∀ g, CombatInvariant.Inv decks g → g.phase = .Damage → g.first_damage_step = false →
    g.outcome = none → Zero g → Fits g (plan g)

/-- The selected pass policy closes both post-damage windows, or leaves an
    already terminal combat unchanged. -/
def ClosedAfter (g r : Game) : Prop :=
  (g.phase = .Main2 ∧ r = g) ∨
    ∃ pool, g.priority_point = some .AfterDamage ∧
      InteractionMana.amounts pool = List.replicate 6 0 ∧ r = InteractionEndCombat.finished g pool

theorem closed_phase {g r} (h : ClosedAfter g r) : r.phase = .Main2 := by
  rcases h with ⟨phase,rfl⟩ | ⟨pool,point,zero,rfl⟩
  · exact phase
  · rfl

theorem reach_bounded {transition n g P} (h : Reach transition n g P) : Bounded transition n g P := by
  induction n generalizing g with
  | zero => exact h
  | succ n ih =>
    obtain ⟨a,step⟩ := h
    refine Or.inr ⟨a,WP.spec_mono step ?_⟩
    rintro ⟨result,r⟩ ⟨ok,rest⟩
    exact ⟨ok,ih rest⟩

theorem close_window {decks g} (h : CombatInvariant.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterDamage)
    (live : g.outcome = none) (passed : g.priority.passed = false) (empty : g.stack.val = []) :
    Bounded Game.apply 4 g (fun r => CombatInvariant.Inv decks r ∧ ClosedAfter g r) := by
  apply bounded_mono (reach_bounded (InteractionEndCombatReach.complete h (by simp [phase]) point live passed empty))
  rintro r ⟨hr,pool,zero,rfl⟩
  exact ⟨hr,Or.inr ⟨pool,point,zero,rfl⟩⟩

theorem close_normal {decks g t after} (h : CombatInvariant.Inv decks after)
    (effect : Resolved g t after) (phase : g.phase = .Damage)
    (normal : g.first_damage_step = false) (empty : g.stack.val = []) :
    Bounded Game.apply 4 after (fun r => CombatInvariant.Inv decks r ∧ ClosedAfter after r) := by
  rcases boundary effect with terminal | point | early
  · exact bounded_stop ⟨h,Or.inl ⟨terminal,rfl⟩⟩
  · rcases window_frame effect phase empty with terminal | ⟨phase',live,actor,protocol,empty'⟩
    · exact bounded_stop ⟨h,Or.inl ⟨terminal,rfl⟩⟩
    · exact close_window h phase' point live (by rw [protocol]) empty'
  · simp [normal] at early

theorem complete_normal {decks g t} (h : CombatInvariant.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (live : g.outcome = none)
    (normal : g.first_damage_step = false) (plan : Fits g t) :
    Bounded Game.apply 205 g (fun r => CombatInvariant.Inv decks r ∧
      ∃ after, Resolved g t after ∧ ClosedAfter after r) := by
  have empty := AdvancedCombatData.empty_stack h (Or.inr phase) point
  apply bounded_bind (m := 4) (complete h phase point holder live plan)
  rintro after ⟨ha,effect⟩
  apply bounded_mono (close_normal ha effect phase normal empty)
  rintro r ⟨hr,closed⟩
  exact ⟨hr,after,effect,closed⟩

/-- The second matrix is selected at the actual normal allocation boundary. -/
def NormalResolved (middle : Game) (normal : Game → Target) (r : Game) : Prop :=
  ∃ pool ready, InteractionMana.amounts pool = List.replicate 6 0 ∧
    middle.priority_point = some .AfterFirstDamage ∧
    AdvancedAdvance.Transition (InteractionResumeCombat.closed {middle with mana := Array.repeat 2#usize pool}) ready ∧
    (ClosedAfter ready r ∨
      (ready.phase = .Damage ∧ ready.first_damage_step = false ∧ Zero ready ∧
        ∃ after, Resolved ready (normal ready) after ∧ ClosedAfter after r))

def CombatResolved (g : Game) (first : Target) (normal : Game → Target) (r : Game) : Prop :=
  ∃ middle, Resolved g first middle ∧ (ClosedAfter middle r ∨ NormalResolved middle normal r)

theorem complete_early {decks middle} (h : CombatInvariant.Inv decks middle)
    (phase : middle.phase = .Damage) (point : middle.priority_point = some .AfterFirstDamage)
    (actor : middle.actor = middle.active) (protocol : middle.priority = ⟨middle.active,middle.active,false⟩)
    (hfirst : middle.first_damage_step = false) (empty : middle.stack.val = [])
    (live : middle.outcome = none) (zero : Zero middle)
    (normal : Game → Target) (hnormal : NormalPlan decks normal) :
    Bounded Game.apply 207 middle (fun r => CombatInvariant.Inv decks r ∧ NormalResolved middle normal r) := by
  apply bounded_bind (m := 205) (reach_bounded (InteractionResumeCombatReach.resume h phase point
    actor (by rw [protocol]) (by rw [protocol]) hfirst empty live))
  rintro ready ⟨hr,pool,hpool,transition⟩
  have saved := transition
  cases transition with
  | pending i pending =>
    have readyphase : (InteractionResumeCombat.closed {middle with mana := Array.repeat 2#usize pool}).phase = .Damage := phase
    have readyfirst : (InteractionResumeCombat.closed {middle with mana := Array.repeat 2#usize pool}).first_damage_step = false := hfirst
    have readyzero : Zero (InteractionResumeCombat.closed {middle with mana := Array.repeat 2#usize pool}) := zero
    have fits := hnormal _ hr readyphase readyfirst live readyzero
    apply bounded_mono (complete_normal hr readyphase rfl (by change middle.priority.holder = middle.active; rw [protocol]) live readyfirst fits)
    rintro r ⟨hh,after,resolved,closed⟩
    exact ⟨hh,pool,_,hpool,point,saved,Or.inr ⟨readyphase,readyfirst,readyzero,after,resolved,closed⟩⟩
  | terminal result hn effect over =>
    exact bounded_stop ⟨hr,pool,_,hpool,point,saved,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
  | normal result pruned hn effect alive normal frame retained =>
    have resultphase : (InteractionCombatAdvance.opened pruned .AfterDamage).phase = .Damage := by
      change pruned.phase = .Damage
      rw [frame]
      exact (AdvancedClock.effect_frames effect).2.1.trans phase
    have resultlive : (InteractionCombatAdvance.opened pruned .AfterDamage).outcome = none := by
      change pruned.outcome = none
      rw [frame]
      exact alive
    have resultempty : (InteractionCombatAdvance.opened pruned .AfterDamage).stack.val = [] := by
      change pruned.stack.val = []
      rw [frame,AdvancedEffectFacts.frame effect]
      exact empty
    apply bounded_mono (bounded_add (close_window hr resultphase rfl resultlive rfl resultempty) 201)
    rintro r ⟨hh,closed⟩
    exact ⟨hh,pool,_,hpool,point,saved,Or.inl closed⟩
  | early result pruned hn effect alive early frame retained =>
    have nofirst : result.first_damage_step = false := (AdvancedClock.effect_frames effect).2.2.1.trans hfirst
    simp [nofirst] at early

/-- Two matrices plus their real response windows require at most 408 exported
    actions under the explicit no-response policy. -/
theorem complete_combat {decks g t} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (ht : Fits g t)
    (normal : Game → Target) (hnormal : NormalPlan decks normal) :
    Bounded Game.apply 408 g (fun r => CombatInvariant.Inv decks r ∧ CombatResolved g t normal r) := by
  have empty := AdvancedCombatData.empty_stack h (Or.inr hp) point
  apply bounded_bind (m := 207) (complete h hp point holder ho ht)
  rintro middle ⟨hv,he⟩
  rcases boundary he with terminal | damage | first
  · exact bounded_stop ⟨hv,middle,he,Or.inl (Or.inl ⟨terminal,rfl⟩)⟩
  · rcases window_frame he hp empty with terminal | ⟨phase,live,actor,protocol,empty'⟩
    · exact bounded_stop ⟨hv,middle,he,Or.inl (Or.inl ⟨terminal,rfl⟩)⟩
    · apply bounded_mono (bounded_add (close_window hv phase damage live (by rw [protocol]) empty') 203)
      rintro r ⟨hr,closed⟩
      exact ⟨hr,middle,he,Or.inl closed⟩
  · obtain ⟨_,hfirst,phase,live,zero⟩ := unfinished he hp first.2.2.2
    rcases window_frame he hp empty with terminal | ⟨phase',live',actor,protocol,empty'⟩
    · exact bounded_stop ⟨hv,middle,he,Or.inl (Or.inl ⟨terminal,rfl⟩)⟩
    apply bounded_mono (complete_early hv phase first.2.2.2 actor protocol hfirst empty' live zero normal hnormal)
    rintro r ⟨hr,done⟩
    exact ⟨hr,middle,he,Or.inr done⟩

theorem normal_phase {g plan r} (h : NormalResolved g plan r) : r.phase = .Main2 := by
  obtain ⟨pool,ready,_,_,_,done⟩ := h
  rcases done with closed | ⟨_,_,_,after,_,closed⟩ <;> exact closed_phase closed

theorem combat_phase {g first plan r} (h : CombatResolved g first plan r) : r.phase = .Main2 := by
  obtain ⟨middle,_,done⟩ := h
  rcases done with closed | normal
  · exact closed_phase closed
  · exact normal_phase normal

end AdvancedAllocationTargets
