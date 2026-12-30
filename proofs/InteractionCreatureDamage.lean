import InteractionTargets
import CombatMark
import PreventionSemantics

open Aeneas Aeneas.Std mtg_engine

namespace InteractionCreatureDamage
noncomputable section

def dealt (p : Permanent) (amount : U16) : U16 :=
  if p.token.isSome then amount else PreventionSemantics.dealt (Mana.facts p.card).ability amount

theorem dealt_bound (p : Permanent) (amount : U16) : (dealt p amount).val ≤ amount.val := by
  unfold dealt
  split
  · omega
  · cases (Mana.facts p.card).ability <;> simp [PreventionSemantics.dealt]

theorem prevention (p : Permanent) (amount : U16) (hc : p.card.val < 60) :
    Permanent.damage_after_prevention p amount = .ok (dealt p amount) := by
  cases ht : p.token with
  | none =>
    simpa [dealt, ht] using PreventionSemantics.target p (Mana.facts p.card) amount ht
      (Mana.expanded_facts_refines p.card hc)
  | some definition => simp [Permanent.damage_after_prevention, Permanent.intrinsic_ability,
      ht, dealt, core.option.Option.is_some]


def marked (id : U8) (amount : U16) (p : Permanent) : TwoDeck.Permanent :=
  {TwoDeck.permanent p with damage := p.damage.val + if p.id = id then (dealt p amount).val else 0}

def damagePrefix (id : U8) (amount : U16) (ps : List Permanent) (n : Nat) : List TwoDeck.Permanent :=
  ps.mapIdx (fun i p => if i < n then marked id amount p else TwoDeck.permanent p)

@[simp] theorem damagePrefix_length (id : U8) (amount : U16) (ps : List Permanent) (n : Nat) :
    (damagePrefix id amount ps n).length = ps.length := by simp [damagePrefix]

theorem damagePrefix_get (id : U8) (amount : U16) (ps : List Permanent) (n i : Nat)
    (hi : i < ps.length) :
    (damagePrefix id amount ps n)[i]'(by simpa using hi) =
      if i < n then marked id amount ps[i] else TwoDeck.permanent ps[i] := by simp [damagePrefix]

theorem damagePrefix_succ (id : U8) (amount : U16) (ps : List Permanent) (n : Nat)
    (hn : n < ps.length) :
    damagePrefix id amount ps (n+1) = (damagePrefix id amount ps n).set n (marked id amount ps[n]) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < ps.length := by simpa using hj1
    rw [damagePrefix_get id amount ps (n+1) j hj, List.getElem_set]
    by_cases hnj : n = j
    · subst j; simp
    · simp only [hnj, ↓reduceIte, damagePrefix_get id amount ps n j hj]
      have he : j < n+1 ↔ j < n := by omega
      simp [he]

theorem damagePrefix_end (id : U8) (amount : U16) (ps : List Permanent) :
    damagePrefix id amount ps ps.length = ps.map (marked id amount) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hn : i < ps.length := by simpa using hi
    simp [damagePrefix_get id amount ps ps.length i hn, hn]

def fields (g : Game) :=
  (g.seats, g.active, g.actor, g.turn, g.phase, g.rng, g.next_id,
    g.land_played, g.priority_point, g.mana, g.stack, g.triggers, g.priority, g.combat,
    g.first_damage_step, g.early_participants, g.kept, g.declarations,
    g.mulligans, g.bottom, g.outcome)

/-- The scan changes only damage on matching IDs. The arithmetic premise is
    explicit; uniqueness is not needed for this scan's correspondence. -/
@[step] theorem scan (g : Game) (amount : U16) (id : U8) (seat : Usize)
    (hseat : seat.val < 2) (s : Seat) (hs : g.seats.val[seat.val]'(by simpa using hseat) = s)
    (hb : s.board.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 60)
    (hadd : ∀ p ∈ s.board.val, p.id = id → p.damage.val + amount.val ≤ 65535) :
    Game.damage_target_loop0_loop0 g amount id seat 0#usize ⦃ r =>
      ∃ out, r = fields {g with seats := g.seats.set seat out} ∧
        out.life = s.life ∧ out.hand = s.hand ∧ out.library = s.library ∧
        out.graveyard = s.graveyard ∧ out.board.val.map TwoDeck.permanent = s.board.val.map (marked id amount) ⦄ := by
  unfold Game.damage_target_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => s.board.length - x.2.val)
    (fun x => x.2.val ≤ s.board.length ∧ ∃ cur,
      x.1 = {g with seats := g.seats.set seat cur} ∧
      cur.life = s.life ∧ cur.hand = s.hand ∧ cur.library = s.library ∧ cur.graveyard = s.graveyard ∧
      cur.board.val.map TwoDeck.permanent = damagePrefix id amount s.board.val x.2.val)
  · rintro ⟨game, i⟩ ⟨hi, cur, he, hl, hh, hlib, hg, hboard⟩
    dsimp only at hi he hboard
    subst game
    have hlen : cur.board.val.length = s.board.val.length := by
      have he := congrArg List.length hboard
      simpa using he
    unfold Game.damage_target_loop0_loop0.body
    step as ⟨actual, hactual⟩
    have heq : actual = cur := by simpa [Array.set_val_eq, hseat] using hactual
    subst actual
    rw [heq]
    by_cases hlt : i < alloc.vec.Vec.len cur.board
    · have hidx : i.val < cur.board.val.length := by scalar_tac
      have hiorig : i.val < s.board.val.length := by omega
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hpold : p = s.board.val[i.val] := by
        apply CombatMark.permanent_injective
        have he := congrArg (fun ps => ps[i.val]?) hboard
        simpa [List.getElem?_map, List.getElem?_eq_getElem hidx,
          List.getElem?_eq_getElem (by simpa using hiorig : i.val < (damagePrefix id amount s.board.val i.val).length),
          damagePrefix_get id amount s.board.val i.val i.val hiorig, hp] using he
      by_cases hid : p.id = id
      · simp only [hid, ↓reduceIte]
        step as ⟨selected, hselected⟩
        have same : selected = p := hselected.trans hp.symm
        subst selected
        rw [← hp]
        rw [prevention p amount (hc p (by rw [hpold]; exact List.getElem_mem _))]
        simp only [bind_ok]
        step as ⟨actual, back, hactual, hback⟩
        have heq : actual = cur := by simpa [Array.set_val_eq, hseat] using hactual
        subst actual
        rw [heq]
        step as ⟨p1, back1, hp1, hback1⟩
        have hp1eq : p1 = p := hp1.trans hp.symm
        subst p1
        have sum := hadd p (by rw [hpold]; exact List.getElem_mem _) hid
        have reduced := dealt_bound p amount
        step as ⟨damage, hdamage⟩
        step as ⟨next, hnext⟩
        refine ⟨by scalar_tac, ⟨{cur with board := cur.board.set i {p with damage}}, ?_, hl, hh, hlib, hg, ?_⟩, by scalar_tac⟩
        · simp only [hback, hback1, ← hp, Game.mk.injEq, true_and, and_true]
          apply (Array.eq_iff _ _).mpr
          simp [Array.set_val_eq, List.set_set]
        · simp only [alloc.vec.Vec.set_val_eq, List.map_set, hboard, hnext]
          rw [damagePrefix_succ id amount s.board.val i.val hiorig]
          congr 1
          simp [marked, TwoDeck.permanent, ← hpold, hid, hdamage, ← hp]
      · simp only [hid, ↓reduceIte]
        step as ⟨next, hnext⟩
        refine ⟨by scalar_tac, ⟨cur, rfl, hl, hh, hlib, hg, ?_⟩, by scalar_tac⟩
        rw [hnext, damagePrefix_succ id amount s.board.val i.val hiorig]
        have hmark : marked id amount s.board.val[i.val] = TwoDeck.permanent p := by simp [← hpold, marked, hid, TwoDeck.permanent]
        rw [hmark, ← hboard, hp, ← List.map_set]
        simp [List.set_getElem_self]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = s.board.val.length := by scalar_tac
      exact ⟨cur, rfl, hl, hh, hlib, hg, by simpa [hend, damagePrefix_end] using hboard⟩
  · refine ⟨by scalar_tac, s, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · have hset : g.seats.set seat s = g.seats := by
        rw [← hs]
        exact Array.set_getElem_eq g.seats seat (by simpa using hseat)
      simp [hset]
    · apply List.ext_getElem <;> simp [damagePrefix]

end
end InteractionCreatureDamage
