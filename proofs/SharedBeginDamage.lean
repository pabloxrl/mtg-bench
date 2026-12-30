import SharedLookup
import AdvancedParticipation
import PermanentKeywords
import AdvancedSurvivors

open Aeneas Aeneas.Std mtg_engine
namespace SharedBeginDamage
open AdvancedSurvivors

def early (g : Game) (player : Player) (id : U8) : List U8 :=
  match (board g player).val.find? (fun p => p.id == id) with
  | none => []
  | some p => if ((p.token.isNone && TwoDeck.firstStrike p.card.val) || p.temporary.grants.first_strike) || ((p.token.isNone && TwoDeck.doubleStrike p.card.val) || p.temporary.grants.double_strike) then [p.id] else []

theorem early_length (g : Game) (player : Player) (id : U8) : (early g player id).length ≤ 1 := by
  unfold early
  split <;> (try split) <;> simp

theorem early_list_length (g : Game) (player : Player) (ids : List U8) :
    (ids.flatMap (early g player)).length ≤ ids.length := by
  induction ids with
  | nil => simp
  | cons id ids ih =>
    have := early_length g player id
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

@[step] theorem blockers (g : Game) (ids : alloc.vec.Vec U8) (start : alloc.vec.Vec U8)
    (hi : ids.length ≤ 240) (hs : start.length ≤ 60000)
    (hb : (board g (Foundation.other g.active)).length ≤ 240)
    (hu : ∀ p ∈ (board g (Foundation.other g.active)).val,
      ∀ q ∈ (board g (Foundation.other g.active)).val, p.id = q.id → p = q)
    (hc : ∀ p ∈ (board g (Foundation.other g.active)).val, p.card.val < 60) :
    Game.begin_damage_loop0_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step start g.kept g.declarations
      g.mulligans g.bottom g.outcome ids 0#usize
      ⦃ r => r.val = start.val ++ ids.val.flatMap (early g (Foundation.other g.active)) ⦄ := by
  unfold Game.begin_damage_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => ids.length - x.2.val)
    (fun x => x.2.val ≤ ids.length ∧
      x.1.val = start.val ++ (ids.val.take x.2.val).flatMap (early g (Foundation.other g.active)))
  · rintro ⟨out, j⟩ ⟨hj, hout⟩
    dsimp only at hj hout
    have hl : out.length ≤ 60240 := by
      change out.val.length ≤ 60240
      rw [hout, List.length_append]
      have := early_list_length g (Foundation.other g.active) (ids.val.take j.val)
      have := List.length_take_le j.val ids.val
      change start.val.length ≤ 60000 at hs
      omega
    unfold Game.begin_damage_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len ids
    · have hidx : j.val < ids.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [Foundation.player_other_refines]
      simp only [bind_ok]
      step as ⟨id, hid⟩
      step with SharedLookup.permanent_total {g with early_participants := out}
        (Foundation.other g.active) id hb hu as ⟨found, hf⟩
      simp only [hf]
      have hn : (ids.val.take (j.val + 1)).flatMap (early g (Foundation.other g.active)) =
          (ids.val.take j.val).flatMap (early g (Foundation.other g.active)) ++ early g (Foundation.other g.active) id := by
        rw [hid]
        rw [List.take_add_one]
        simp only [List.getElem?_eq_getElem hidx, Option.toList_some,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases hfind : (board g (Foundation.other g.active)).val.find? (fun p => p.id == id) with
      | none =>
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == id) = none from hfind, bind_ok]
        have hearly : early g (Foundation.other g.active) id = [] := by simp [early, hfind]
        step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simpa [hj1, hn, hearly] using hout
      | some p =>
        have hp : p ∈ (board g (Foundation.other g.active)).val := List.mem_of_find?_eq_some hfind
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == id) = some p from hfind, bind_ok]
        rw [PermanentKeywords.expanded_refines p (hc p hp)]
        simp only [bind_ok, AdvancedKeywords.early_refines, SpellCharacteristics.grants, PermanentKeywords.first, PermanentKeywords.double]
        split_ifs with he
        all_goals step
        all_goals try step
        all_goals simp_all [early, List.append_assoc]
        all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : j.val = ids.length := by scalar_tac
      simpa [he] using hout
  · simp

def combatEarly (g : Game) (c : Combat) : List U8 :=
  early g g.active c.attacker ++ c.blockers.val.flatMap (early g (Foundation.other g.active))

theorem combatEarly_length (g : Game) (c : Combat) (h : c.blockers.length ≤ 240) :
    (combatEarly g c).length ≤ 241 := by
  have := early_length g g.active c.attacker
  have := early_list_length g (Foundation.other g.active) c.blockers.val
  simp only [combatEarly, List.length_append]
  change c.blockers.val.length ≤ 240 at h
  omega

theorem combat_list_length (g : Game) (cs : List Combat)
    (h : ∀ c ∈ cs, c.blockers.length ≤ 240) :
    (cs.flatMap (combatEarly g)).length ≤ 241 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := combatEarly_length g c (h c (by simp))
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

@[step] theorem combat_loop (g : Game) (hcs : g.combat.length ≤ 240)
    (hb : ∀ p, (board g p).length ≤ 240)
    (hu : ∀ player, ∀ p ∈ (board g player).val,
      ∀ q ∈ (board g player).val, p.id = q.id → p = q)
    (hc : ∀ player, ∀ p ∈ (board g player).val, p.card.val < 60)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.begin_damage_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step (alloc.vec.Vec.new U8) g.kept
      g.declarations g.mulligans g.bottom g.outcome 0#usize
      ⦃ r => r.val = g.combat.val.flatMap (combatEarly g) ⦄ := by
  unfold Game.begin_damage_loop0
  apply loop.spec_decr_nat
    (fun x => g.combat.length - x.2.val)
    (fun x => x.2.val ≤ g.combat.length ∧
      x.1.val = (g.combat.val.take x.2.val).flatMap (combatEarly g))
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    dsimp only at hi hout
    have hl : out.length ≤ 57840 := by
      change out.val.length ≤ 57840
      rw [hout]
      have := combat_list_length g (g.combat.val.take i.val)
        (fun c h => hblocks c (List.mem_of_mem_take h))
      have := List.length_take_le i.val g.combat.val
      omega
    unfold Game.begin_damage_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len g.combat
    · have hidx : i.val < g.combat.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c, hce⟩
      have hcm : c ∈ g.combat.val := by rw [hce]; exact List.getElem_mem _
      step with CombatMenus.clone_combat c as ⟨copy, hcopy⟩
      subst copy
      step with SharedLookup.permanent_total {g with early_participants := out}
        g.active c.attacker (hb g.active) (hu g.active) as ⟨found, hf⟩
      simp only [hf]
      have hn : (g.combat.val.take (i.val + 1)).flatMap (combatEarly g) =
          (g.combat.val.take i.val).flatMap (combatEarly g) ++ combatEarly g c := by
        rw [hce, List.take_add_one]
        simp only [List.getElem?_eq_getElem hidx, Option.toList_some,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases hfind : (board g g.active).val.find? (fun p => p.id == c.attacker) with
      | none =>
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) = none from hfind, bind_ok]
        step with blockers g c.blockers out (hblocks c hcm) (by omega)
          (hb (Foundation.other g.active)) (hu (Foundation.other g.active)) (hc (Foundation.other g.active)) as ⟨next, hnext⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simpa [hi1, hn, combatEarly, early, hfind, hout] using hnext
      | some p =>
        have hp : p ∈ (board g g.active).val := List.mem_of_find?_eq_some hfind
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) = some p from hfind, bind_ok]
        rw [PermanentKeywords.expanded_refines p (hc g.active p hp)]
        simp only [bind_ok, AdvancedKeywords.early_refines, SpellCharacteristics.grants, PermanentKeywords.first, PermanentKeywords.double]
        split_ifs with he
        · step as ⟨out1, hout1⟩
          step with blockers g c.blockers out1 (hblocks c hcm) (by scalar_tac)
            (hb (Foundation.other g.active)) (hu (Foundation.other g.active)) (hc (Foundation.other g.active)) as ⟨next, hnext⟩
          step as ⟨i1, hi1⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          simpa [hi1, hn, combatEarly, early, hfind, he, hout1, hout, List.append_assoc] using hnext
        · step with blockers g c.blockers out (hblocks c hcm) (by omega)
            (hb (Foundation.other g.active)) (hu (Foundation.other g.active)) (hc (Foundation.other g.active)) as ⟨next, hnext⟩
          step as ⟨i1, hi1⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          simpa [hi1, hn, combatEarly, early, hfind, he, hout] using hnext
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = g.combat.length := by scalar_tac
      simpa [he] using hout
  · simp

/-- The actual initializer records all and only early-strike combat participants
    in declaration order, then chooses a first step exactly when that list is nonempty. -/
@[step] theorem begin_damage (g : Game) (hcs : g.combat.length ≤ 240)
    (hb : ∀ p, (board g p).length ≤ 240)
    (hu : ∀ player, ∀ p ∈ (board g player).val,
      ∀ q ∈ (board g player).val, p.id = q.id → p = q)
    (hc : ∀ player, ∀ p ∈ (board g player).val, p.card.val < 60)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.begin_damage g ⦃ r =>
      r.early_participants.val = g.combat.val.flatMap (combatEarly g) ∧
      r = {g with early_participants := r.early_participants, first_damage_step := !r.early_participants.val.isEmpty} ⦄ := by
  unfold Game.begin_damage
  step with combat_loop g hcs hb hu hc hblocks as ⟨participants, hp⟩
  simp only [alloc.vec.Vec.is_empty, bind_ok, WP.spec_ok]
  refine ⟨hp, ?_⟩
  congr 1
  change decide (¬ (decide (participants.val.length = 0) = true)) = !participants.val.isEmpty
  generalize participants.val = xs
  cases xs <;> rfl

#print axioms begin_damage
end SharedBeginDamage
