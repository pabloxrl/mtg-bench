import OpeningRound

open Aeneas Aeneas.Std mtg_engine

namespace OpeningTransition
open Opening OpeningActions OpeningRound Mulligan

def actorIndex : Player → Usize | .One => 0#usize | .Two => 1#usize

theorem player_index_exact (p : Player) : Player.index p = .ok (actorIndex p) := by
  exact Foundation.player_index_refines p

theorem actor_index_bound (p : Player) : (actorIndex p).val < 2 := by
  cases p <;> decide +kernel

def declared (g : Game) (m : Bool) : Game :=
  { g with declarations := g.declarations.set (actorIndex g.actor) (some (if m then .Mulligan else .Keep)) }

def pending (g : Game) : Option Usize := first
  (!g.kept.val[0] && g.declarations.val[0].isNone)
  (!g.kept.val[1] && g.declarations.val[1].isNone)

/-- Before the last public declaration only the declaration and deciding player
    change. Once all eligible players have declared, redraws resolve in order,
    declarations clear, and pending bottom selections precede the next round. -/
def DeclarationEffect (g : Game) (m : Bool) (g' : Game) : Prop :=
  let d := declared g m
  match pending d with
  | some i => g' = { d with actor := if i = 0#usize then .One else .Two }
  | none => ∃ ss rr kk mm bb,
      (∀ p, Resolved (get d.declarations p) (get g.seats p) (get g.kept p)
        (get g.mulligans p) (get g.bottom p) (get ss p) (get kk p) (get mm p) (get bb p)) ∧
      g' = advanceGame { d with seats := ss, rng := rr, kept := kk, mulligans := mm, bottom := bb, declarations := Array.repeat 2#usize none }

private theorem self_ne (p : Player) :
    core.cmp.PartialEq.ne.trait_default Player.Insts.CoreCmpPartialEqPlayer p p = .ok false := by
  cases p <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]

@[simp] theorem advance_triggers (g : Game) : (advanceGame g).triggers = g.triggers := by
  unfold advanceGame
  split_ifs <;> rfl

@[simp] theorem advance_outcome (g : Game) : (advanceGame g).outcome = g.outcome := by
  unfold advanceGame
  split_ifs <;> rfl

theorem declaration_spec (g : Game) (m : Bool)
    (hp : g.phase = .Mulligan) (ho : g.outcome = none) (hw : g.priority_point = none)
    (hlegal : m = true → (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7)
    (hs : ∀ p, (get g.seats p).hand.length + (get g.seats p).library.length = 40)
    (hm : ∀ p, get (declared g m).declarations p = some .Mulligan → (get g.mulligans p).val < 7)
    (ht : g.triggers.pending.val = []) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ DeclarationEffect g m r.2 ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte, self_ne, bind_ok]
  step with mulligan_menu_spec g hp ho hw ht
  rw [contains_refines]
  simp only [alloc.vec.Vec.deref]
  have hmem : (if m then Action.Mulligan else Action.Keep) ∈ v.val := by
    rw [v_post]
    cases hmval : m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp
    · have h := hlegal hmval
      simp [h]
  simp only [bind_ok, Slice.from_val, hmem, decide_true, ↓reduceIte]
  cases hmval : m <;> simp [action_eq, player_index_exact, round1_same]
  all_goals
    have hb := actor_index_bound g.actor
    step
    rw [next_declaration_refines]
    simp only [bind_ok]
    generalize hx : first (!g.kept.val[0] && a.val[0].isNone)
      (!g.kept.val[1] && a.val[1].isNone) = o
    cases o with
    | none =>
      have hma : ∀ p, get a p = some .Mulligan → (get g.mulligans p).val < 7 := by
        simpa only [hmval, declared, Bool.false_eq_true, ↓reduceIte, ← a_post] using hm
      step with round_spec a g.seats g.rng g.kept g.mulligans g.bottom hs hma
        as ⟨ss, rr, kk, mm, bb, hresolve⟩
      rw [advance_exact]
      simp only [bind_ok, advance_triggers, advance_outcome, ho, TriggerPlacement.empty_actor_eq _ ht,
        core.option.Option.is_none, Option.isNone_none, ↓reduceIte, WP.spec_ok]
      constructor
      · trivial
      · simp only [DeclarationEffect, declared, pending, Bool.false_eq_true, ↓reduceIte, ← a_post, hx]
        refine ⟨ss, rr, kk, mm, bb, hresolve, ?_⟩
        simp [ho]
    | some j =>
      dsimp only
      split_ifs <;> simp_all [DeclarationEffect, declared, pending]

def actorFin (p : Player) : Fin 2 := ⟨(actorIndex p).val, actor_index_bound p⟩

@[simp] theorem actor_get {α} (a : Array α 2#usize) (p : Player) :
    get a (actorFin p) = TwoDeck.atPlayer a (TwoDeck.player p) := by
  cases p <;> simp [OpeningRound.get, actorFin, actorIndex, TwoDeck.atPlayer, TwoDeck.player]

/-- The selected card is removed without reordering the remaining hand and
    inserted after previously selected bottom cards. The first is deepest. -/
def BottomEffect (g : Game) (index : Usize) (g' : Game) : Prop :=
  let p := actorFin g.actor
  let s := get g.seats p
  ∃ hand library b,
    hand.val = s.hand.val.eraseIdx index.val ∧
    library.val = s.library.val.insertIdx
      ((get g.mulligans p).val - (get g.bottom p).val) s.hand.val[index.val]! ∧
    b.val + 1 = (get g.bottom p).val ∧
    g' = advanceGame { g with seats := g.seats.set (actorIndex g.actor) { s with hand, library }, bottom := g.bottom.set (actorIndex g.actor) b }

theorem bottom_spec (g : Game) (index : Usize)
    (hp : g.phase = .Bottom) (ho : g.outcome = none) (hw : g.priority_point = none)
    (hhand : (get g.seats (actorFin g.actor)).hand.length ≤ 7)
    (hi : index.val < (get g.seats (actorFin g.actor)).hand.length)
    (hcards : (get g.seats (actorFin g.actor)).hand.length +
      (get g.seats (actorFin g.actor)).library.length = 40)
    (hcount : (get g.mulligans (actorFin g.actor)).val ≤ 7)
    (hbottom : 0 < (get g.bottom (actorFin g.actor)).val ∧
      (get g.bottom (actorFin g.actor)).val ≤ (get g.mulligans (actorFin g.actor)).val)
    (ht : g.triggers.pending.val = []) :
    Game.apply g g.actor (.Bottom index) ⦃ r => r.1 = .Ok () ∧ BottomEffect g index r.2 ⦄ := by
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte, self_ne, bind_ok]
  step with bottom_menu_spec g hp ho hw (by simpa using hhand) ht
  rw [contains_refines]
  have hmem : Action.Bottom index ∈ v.val := by
    rw [v_post]
    apply List.mem_append_left
    unfold bottoms
    apply List.mem_map.mpr
    refine ⟨index.val, List.mem_range.mpr (by simpa using hi), ?_⟩
    simp
  simp only [alloc.vec.Vec.deref, bind_ok, Slice.from_val, hmem, decide_true, ↓reduceIte,
    player_index_exact]
  try simp only [bind_ok]
  have hb := actor_index_bound g.actor
  dsimp only [OpeningRound.get, actorFin] at hhand hi hcards hcount hbottom
  step
  step with CardMoves.remove_spec
  step
  step
  step
  step with UScalar.cast_inBounds_spec
  step
  have hs2 : s2 = { s1 with hand := v1 } := by
    simpa [index_mut_back_post, Array.set_val_eq] using s2_post
  subst s2
  step
  step
  step
  rw [advance_exact]
  simp only [bind_ok, advance_triggers, advance_outcome, ho, TriggerPlacement.empty_actor_eq _ ht,
        core.option.Option.is_none, Option.isNone_none, ↓reduceIte, WP.spec_ok]
  refine ⟨True.intro, ?_⟩
  unfold BottomEffect
  refine ⟨v1, v2, i4, ?_, ?_, ?_, ?_⟩
  · simpa only [OpeningRound.get, actorFin, ← s1_post] using c_post1
  · simpa only [hs2, offset_post, i3_post, i1_post, i2_post, c_post,
      OpeningRound.get, actorFin, ← s1_post] using v2_post
  · dsimp only [OpeningRound.get, actorFin]
    scalar_tac
  · simp only [hs2]
    congr 1
    simp [OpeningRound.get, actorFin, index_mut_back1_post, index_mut_back_post,
      a1_post, s1_post, ho, Array.eq_iff, Array.set_val_eq]

end OpeningTransition
