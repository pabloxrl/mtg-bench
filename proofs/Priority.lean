import Composition
import ManaTrace
import InteractionTiming

open Aeneas Aeneas.Std mtg_engine

namespace Priority

/-- Creature and sorcery timing requires the active player's main phase and an empty stack. Instant response timing is handled separately. -/
def CastTiming (active actor : Player) (phase : Phase) (stackDepth : Nat) : Prop :=
  actor = active ∧ (phase = .Main1 ∨ phase = .Main2) ∧ stackDepth = 0

def Quiet (phase : Phase) (stackDepth : Nat) : Prop :=
  (phase ≠ .Main1 ∧ phase ≠ .Main2) ∨ 0 < stackDepth

theorem no_quiet_cast (active actor : Player) (phase : Phase) (depth : Nat)
    (h : Quiet phase depth) : ¬ CastTiming active actor phase depth := by
  rintro ⟨_,hphase,hdepth⟩
  rcases h with ⟨h1,h2⟩ | hd
  · rcases hphase with h | h
    · exact h1 h
    · exact h2 h
  · omega

/-- An empty-response window explicitly tracks priority, consecutive passes and
each player's remaining basic-land activations. Mana abilities keep priority and
interrupt the consecutive-pass sequence. -/
structure Window where
  holder : Player
  passed : Bool
  one : Nat
  two : Nat
  closed : Bool
  deriving DecidableEq

def reserve (s : Window) : Player → Nat
  | .One => s.one
  | .Two => s.two

inductive Event where
  | pass (player : Player)
  | activate (player : Player)
  deriving DecidableEq

inductive Step : Window → Event → Window → Prop where
  | first (p : Player) (n m : Nat) :
      Step ⟨p,false,n,m,false⟩ (.pass p) ⟨Foundation.other p,true,n,m,false⟩
  | second (p : Player) (n m : Nat) :
      Step ⟨p,true,n,m,false⟩ (.pass p) ⟨p,true,n,m,true⟩
  | manaOne (passed : Bool) (n m : Nat) :
      Step ⟨.One,passed,n+1,m,false⟩ (.activate .One) ⟨.One,false,n,m,false⟩
  | manaTwo (passed : Bool) (n m : Nat) :
      Step ⟨.Two,passed,n,m+1,false⟩ (.activate .Two) ⟨.Two,false,n,m,false⟩

/-- Two passes close the window when nobody activates another land. Interrupting
those passes consumes a finite resource, so a quiet window cannot diverge. -/
def fuel (s : Window) : Nat :=
  if s.closed then 0 else 2*(s.one+s.two) + if s.passed then 1 else 2

theorem decreases {s e t} (h : Step s e t) : fuel t < fuel s := by
  cases h with
  | first p n m => simp [fuel]
  | second p n m => simp [fuel]
  | manaOne passed n m | manaTwo passed n m => cases passed <;> simp [fuel] <;> omega

inductive Trace : Window → List Event → Window → Prop where
  | nil (s) : Trace s [] s
  | cons {s e t es last} : Step s e t → Trace t es last → Trace s (e::es) last

theorem length_bound {s es t} (h : Trace s es t) : es.length + fuel t ≤ fuel s := by
  induction h with
  | nil s => simp
  | cons step tail ih => have := decreases step; simp only [List.length_cons]; omega

theorem closed_no_step {s e t} (h : Step s e t) : s.closed = false := by cases h <;> rfl

theorem finish (s : Window) : ∃ es t, Trace s es t ∧ t.closed = true ∧ es.length ≤ 2 := by
  rcases s with ⟨p,passed,n,m,closed⟩
  cases closed with
  | true => exact ⟨[],_,.nil _,rfl,by simp⟩
  | false =>
    cases passed with
    | true => exact ⟨[.pass p],_,.cons (.second p n m) (.nil _),rfl,by simp⟩
    | false => exact ⟨[.pass p,.pass (Foundation.other p)],_,
        .cons (.first p n m) (.cons (.second (Foundation.other p) n m) (.nil _)),rfl,by simp⟩

/-- The projection records who activated mana and erases only priority passes. -/
def actors : List Event → List Player
  | [] => []
  | .pass _ :: es => actors es
  | .activate p :: es => p :: actors es

def spent (players : List Player) (p : Player) : Nat :=
  (players.filter (fun q => decide (q = p))).length

theorem resource_count {s es t} (h : Trace s es t) (p : Player) :
    spent (actors es) p + reserve t p = reserve s p := by
  induction h with
  | nil s => simp [actors,spent]
  | cons step tail ih => cases step <;> cases p <;> simp_all [actors,spent,reserve] <;> omega

/-- Every activation schedule that respects the two players' separate budgets
can be interleaved with legal passes and closed by two final consecutive passes.
This proves completeness of erasing priority passes, not just soundness. -/
theorem schedule (players : List Player) (holder : Player) (n m : Nat)
    (hn : spent players .One ≤ n) (hm : spent players .Two ≤ m) :
    ∃ es t, Trace ⟨holder,false,n,m,false⟩ es t ∧ t.closed = true ∧ actors es = players := by
  induction players generalizing holder n m with
  | nil =>
      exact ⟨[.pass holder,.pass (Foundation.other holder)],_,
        .cons (.first holder n m) (.cons (.second (Foundation.other holder) n m) (.nil _)),rfl,rfl⟩
  | cons p ps ih =>
      cases p with
      | One =>
          cases n with
          | zero => simp [spent] at hn
          | succ n =>
              have hn' : spent ps .One ≤ n := by simp [spent] at hn ⊢; omega
              have hm' : spent ps .Two ≤ m := by simpa [spent] using hm
              obtain ⟨es,t,ht,hclosed,he⟩ := ih .One n m hn' hm'
              cases holder with
              | One => exact ⟨.activate .One :: es,t,.cons (.manaOne false n m) ht,hclosed,by simp [actors,he]⟩
              | Two => exact ⟨.pass .Two :: .activate .One :: es,t,
                  .cons (.first .Two (n+1) m) (.cons (.manaOne true n m) ht),hclosed,by simp [actors,he]⟩
      | Two =>
          cases m with
          | zero => simp [spent] at hm
          | succ m =>
              have hn' : spent ps .One ≤ n := by simpa [spent] using hn
              have hm' : spent ps .Two ≤ m := by simp [spent] at hm ⊢; omega
              obtain ⟨es,t,ht,hclosed,he⟩ := ih .Two n m hn' hm'
              cases holder with
              | One => exact ⟨.pass .One :: .activate .Two :: es,t,
                  .cons (.first .One n (m+1)) (.cons (.manaTwo true n m) ht),hclosed,by simp [actors,he]⟩
              | Two => exact ⟨.activate .Two :: es,t,.cons (.manaTwo false n m) ht,hclosed,by simp [actors,he]⟩

theorem language (players : List Player) (holder : Player) (n m : Nat) :
    (∃ es t, Trace ⟨holder,false,n,m,false⟩ es t ∧ t.closed = true ∧ actors es = players) ↔
      spent players .One ≤ n ∧ spent players .Two ≤ m := by
  constructor
  · rintro ⟨es,t,ht,_,he⟩
    have h1 := resource_count ht .One
    have h2 := resource_count ht .Two
    simp only [reserve,he] at h1 h2
    omega
  · rintro ⟨h1,h2⟩; exact schedule players holder n m h1 h2

/-- Erasing priority control preserves each player's explicit mana activations,
including the floating pool, exactly. The other player's activations stutter in
this player's resource projection. -/
theorem resources {s es t} (h : Trace s es t) (p : Player) (lands : Nat) :
    ∀ floating, ManaTrace.Expanded ⟨lands,reserve s p,floating⟩ []
      ⟨lands,reserve t p,floating + spent (actors es) p⟩ := by
  induction h with
  | nil s => intro f; simpa [actors,spent] using ManaTrace.Expanded.nil (⟨lands,reserve s p,f⟩ : ManaTrace.Resources)
  | cons step tail ih =>
      intro f
      cases step with
      | first holder n m | second holder n m => simpa [actors,reserve] using ih f
      | manaOne passed n m =>
          cases p with
          | One =>
              apply ManaTrace.Expanded.tap
              simpa [actors,spent,reserve,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (f+1)
          | Two => simpa [actors,spent,reserve] using ih f
      | manaTwo passed n m =>
          cases p with
          | One => simpa [actors,spent,reserve] using ih f
          | Two =>
              apply ManaTrace.Expanded.tap
              simpa [actors,spent,reserve,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (f+1)

/-- The independent API menu offers creature casting only in a main phase. -/
theorem menu_cast_main {decks g actions i payment} (h : InterfaceSafety.Domain decks g)
    (hm : InterfaceMenu.Menu g actions) (ha : Action.CastPaid i payment ∈ actions) :
    g.phase = .Main1 ∨ g.phase = .Main2 := by
  have live : g.outcome = none := by
    cases eq : g.outcome <;> simp_all [InterfaceMenu.Menu]
  obtain ⟨r,returned,ok,valid⟩ := InterfaceClone.returns (InterfaceSafety.accepted h live actions hm _ ha)
  have timing := InteractionTiming.paid h g.actor i payment
  rw [returned,WP.spec_ok] at timing
  exact (timing ok).1.2.1

theorem menu_land_main {decks g actions i} (h : InterfaceSafety.Domain decks g)
    (hm : InterfaceMenu.Menu g actions) (ha : Action.PlayLand i ∈ actions) :
    g.phase = .Main1 ∨ g.phase = .Main2 := by
  have live : g.outcome = none := by
    cases eq : g.outcome <;> simp_all [InterfaceMenu.Menu]
  obtain ⟨r,returned,ok,valid⟩ := InterfaceClone.returns (InterfaceSafety.accepted h live actions hm _ ha)
  have timing := InteractionTiming.land h g.actor i
  rw [returned,WP.spec_ok] at timing
  exact (timing ok).1.2.1

theorem cast_timing {decks g} (h : InterfaceSafety.Domain decks g) (p : Player)
    (i : Usize) (payment : interaction.ManaPool) :
    Game.apply g p (.CastPaid i payment) ⦃ r => r.1 = .Ok () →
      CastTiming g.active p g.phase g.stack.length ∧ g.priority_point = none ⦄ := by
  apply WP.spec_mono (InteractionTiming.paid h p i payment)
  intro r timing ok
  obtain ⟨⟨owner,phase,point,empty⟩,actor⟩ := timing ok
  exact ⟨⟨actor,phase,by simp [alloc.vec.Vec.length,empty]⟩,point⟩

theorem land_timing {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (i : Usize) :
    Game.apply g p (.PlayLand i) ⦃ r => r.1 = .Ok () →
      CastTiming g.active p g.phase g.stack.length ∧ g.priority_point = none ⦄ := by
  apply WP.spec_mono (InteractionTiming.land h p i)
  intro r timing ok
  obtain ⟨⟨owner,phase,point,empty⟩,actor⟩ := timing ok
  exact ⟨⟨actor,phase,by simp [alloc.vec.Vec.length,empty]⟩,point⟩

theorem initialized_cast_timing (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      ∀ p i payment, Game.apply g p (.CastPaid i payment) ⦃ r =>
        r.1 = .Ok () → CastTiming g.active p g.phase g.stack.length ∧ g.priority_point = none ⦄ ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks legacy xs)
  rintro g ⟨initial,hi,hh,hg⟩ p i payment
  exact cast_timing hg p i payment

def readyFor (g : Game) (p : Player) : Nat :=
  (Mana.scanned (Mana.availableAt (TurnCleanup.seatAt g p).board.val)
    (TurnCleanup.seatAt g p).board.length).length

/-- The projection retains actual holder and consecutive-pass history. -/
def window (g : Game) : Window := ⟨g.priority.holder,g.priority.passed,readyFor g .One,readyFor g .Two,false⟩

theorem ready_bound {decks g} (h : ActivatedInvariant.Domain decks g) (p : Player) :
    readyFor g p ≤ 40 := by
  have hb := ActivatedAttack.board_bound decks g h.structural.inventory p
  have hn := List.length_filter_le (Mana.availableAt (TurnCleanup.seatAt g p).board.val)
    (List.range (TurnCleanup.seatAt g p).board.length)
  simp only [List.length_range] at hn
  exact Nat.le_trans hn hb

/-- Initialized actual pass effects and casting timing accompany the abstract
    quiet-window resource projection. Its unrestricted activation-language lemma
    applies to a fresh pass sequence; it does not erase the actual pass history. -/
theorem initialized_windows (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      (g.outcome = none → InteractionInvariant.HasPriority g → Game.apply g g.actor .Pass ⦃ r =>
        r.1 = .Ok () ∧ ActivatedPassEffect.Effect g r.2 ⦄) ∧
      (∀ es t, Trace (window g) es t → es.length ≤ 162) ∧
      (g.priority.passed = false → ∀ players,
        (∃ es t, Trace (window g) es t ∧ t.closed = true ∧ actors es = players) ↔
        spent players .One ≤ readyFor g .One ∧ spent players .Two ≤ readyFor g .Two) ∧
      (∀ es t, Trace (window g) es t → ∀ p lands floating,
        ManaTrace.Expanded ⟨lands,reserve (window g) p,floating⟩ []
          ⟨lands,reserve t p,floating + spent (actors es) p⟩) ∧
      (∀ p i payment, (Game.apply g p (.CastPaid i payment) ⦃ r =>
        r.1 = .Ok () → CastTiming g.active p g.phase g.stack.length ∧ g.priority_point = none ⦄) ∧
        (Game.apply g p (.PlayLand i) ⦃ r =>
          r.1 = .Ok () → CastTiming g.active p g.phase g.stack.length ∧ g.priority_point = none ⦄)) ∧
      (∀ p i payment targets, Game.apply g p (.CastTargeted i payment targets) ⦃ r =>
        r.1 = .Ok () → InteractionInvariant.HasPriority g ∧ p = g.priority.holder ∧
        ((Mana.facts (InteractionActivation.seat g).hand.val[i.val]!).card_type = .Instant ∨ InteractionTiming.Sorcery g) ⦄) ∧
      (∀ depth, Quiet g.phase depth → ∀ p, ¬ CastTiming g.active p g.phase depth) ⦄ := by
  apply WP.spec_mono (WP.spec_and (Composition.initialized_history seed decks legacy xs) (ActivatedCoreHistory.initialized seed decks legacy xs))
  rintro g ⟨⟨initial,hi,hh,hg⟩,_,physical⟩
  refine ⟨?_,?_,?_,fun es t ht p lands floating => resources ht p lands floating,
    fun p i payment => ⟨cast_timing hg p i payment,land_timing hg p i⟩,
    fun p i payment targets => InteractionTiming.targeted hg p i payment targets,
    fun depth hquiet p => no_quiet_cast g.active p g.phase depth hquiet⟩
  · intro live priority
    obtain ⟨actions,actual,menu⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total (OpeningRound.get decks) g hg)
    apply WP.spec_mono (Composition.step_refines hg g.actor .Pass)
    intro r result
    have ok := result.1.1.mpr ⟨live,rfl,actions.val,menu,InteractionWaitInvariant.pass_member g live priority actions.val menu⟩
    exact ⟨ok,result.1.2.2 ok⟩
  · intro es t ht
    have hb := length_bound ht
    have h1 := ready_bound physical .One
    have h2 := ready_bound physical .Two
    cases passed : g.priority.passed <;> simp only [fuel,window,passed,Bool.false_eq_true,↓reduceIte] at hb <;> omega
  · intro first players
    simpa [window,first] using language players g.priority.holder (readyFor g .One) (readyFor g .Two)

end Priority
