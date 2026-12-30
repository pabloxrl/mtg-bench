import PermanentLookup
import CombatSupport
import AdvancedDeaths

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedSurvivors

def board (g : Game) (p : Player) := (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board

def live (g : Game) (p : Player) (id : U8) : Bool :=
  ((board g p).val.find? (fun q => q.id == id)).isSome

def Blockers (g : Game) (ids : List U8) := ids.filter (live g (Foundation.other g.active))

@[step] theorem blockers (g : Game) (ids : alloc.vec.Vec U8)
    (hi : ids.length ≤ 40) (hb : (board g (Foundation.other g.active)).length ≤ 40)
    (hu : ∀ p ∈ (board g (Foundation.other g.active)).val,
      ∀ q ∈ (board g (Foundation.other g.active)).val, p.id = q.id → p = q) :
    Game.surviving_combat_loop0_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
      g.mulligans g.bottom g.outcome ids (alloc.vec.Vec.new U8) (alloc.vec.Vec.new U16) 0#usize
      ⦃ r => r.1.val = Blockers g ids.val ∧ r.2.val = List.replicate r.1.length 0#u16 ⦄ := by
  unfold Game.surviving_combat_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => ids.length - x.2.2.val)
    (fun x => x.2.2.val ≤ ids.length ∧
      x.1.val = Blockers g (ids.val.take x.2.2.val) ∧
      x.2.1.val = List.replicate x.1.length 0#u16)
  · rintro ⟨bs, assigned, j⟩ ⟨hj, hbs, ha⟩
    dsimp only at hj hbs ha
    have hbl : bs.length ≤ j.val := by
      change bs.val.length ≤ j.val
      rw [hbs]
      exact le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
    have hal : assigned.length ≤ 40 := by
      change assigned.val.length ≤ 40
      rw [ha, List.length_replicate]
      omega
    unfold Game.surviving_combat_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len ids
    · have hidx : j.val < ids.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [Foundation.player_other_refines]
      simp only [bind_ok]
      step as ⟨id, hid⟩
      step with CombatLookup.permanent_total g (Foundation.other g.active) id hb hu as ⟨found, hf⟩
      simp only [hf, core.option.Option.is_some]
      have hn : Blockers g (ids.val.take (j.val + 1)) = Blockers g (ids.val.take j.val) ++
          (if live g (Foundation.other g.active) id then [id] else []) := by
        simpa [Blockers, hid] using AdvancedDeaths.filter_take_succ ids.val (live g (Foundation.other g.active)) j.val hidx
      split_ifs with hl
      all_goals step
      all_goals try step
      all_goals try step
      all_goals simp_all [List.replicate_add, live, board]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : j.val = ids.length := by scalar_tac
      simpa [he] using And.intro hbs ha
  · simp [Blockers]

def entry (g : Game) (c : Combat) : TwoDeck.Combat :=
  { TwoDeck.combat c with
    blockers := (Blockers g c.blockers.val).map (·.val)
    assigned := List.replicate (Blockers g c.blockers.val).length 0
    assignedPlayer := 0 }

def entries (g : Game) (cs : List Combat) : List TwoDeck.Combat :=
  (cs.filter (fun c => live g g.active c.attacker)).map (entry g)

theorem entries_succ (g : Game) (cs : List Combat) (i : Nat) (hi : i < cs.length) :
    entries g (cs.take (i + 1)) = entries g (cs.take i) ++
      (if live g g.active cs[i].attacker then [entry g cs[i]] else []) := by
  unfold entries
  rw [AdvancedDeaths.filter_take_succ cs _ i hi]
  split <;> simp

@[step] theorem combat_loop (g : Game) (hcs : g.combat.length ≤ 40)
    (hb : ∀ p, (board g p).length ≤ 40)
    (hu : ∀ player, ∀ p ∈ (board g player).val,
      ∀ q ∈ (board g player).val, p.id = q.id → p = q)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.surviving_combat_loop0 g (alloc.vec.Vec.new Combat) 0#usize ⦃ r =>
      ∃ cs, r = (g.seats, g.active, g.actor, g.turn, g.phase, g.rng, g.next_id,
        g.land_played, g.priority_point, g.mana, g.stack, g.triggers, g.priority, g.first_damage_step, g.early_participants, g.kept,
        g.declarations, g.mulligans, g.bottom, g.outcome, cs) ∧
        cs.val.map TwoDeck.combat = entries g g.combat.val ⦄ := by
  unfold Game.surviving_combat_loop0
  apply loop.spec_decr_nat
    (fun x => g.combat.length - x.2.val)
    (fun x => x.2.val ≤ g.combat.length ∧
      x.1.val.map TwoDeck.combat = entries g (g.combat.val.take x.2.val))
  · rintro ⟨cs, i⟩ ⟨hi, hentries⟩
    dsimp only at hi hentries
    have hlen : cs.length ≤ i.val := by
      have he := congrArg List.length hentries
      simp only [List.length_map, entries, List.length_map] at he
      have hf := List.length_filter_le (fun c => live g g.active c.attacker) (g.combat.val.take i.val)
      have ht := List.length_take_le i.val g.combat.val
      change cs.val.length ≤ i.val
      omega
    unfold Game.surviving_combat_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len g.combat
    · have hidx : i.val < g.combat.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c, hc⟩
      step with CombatMenus.clone_combat c as ⟨copy, hcopy⟩
      subst copy
      step with CombatLookup.permanent_total g g.active c.attacker (hb g.active) (hu g.active) as ⟨found, hf⟩
      simp only [hf, core.option.Option.is_some]
      split_ifs with halive
      · step with blockers g c.blockers (hblocks c (by rw [hc]; exact List.getElem_mem _))
          (hb (Foundation.other g.active)) (hu (Foundation.other g.active)) as ⟨result, hbs, ha⟩
        step
        step
        all_goals simp_all [entries_succ, entry, TwoDeck.combat, live, board]
        all_goals scalar_tac
      · step
        all_goals simp_all [entries_succ, live, board]
        all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      refine ⟨cs, rfl, ?_⟩
      have he : i.val = g.combat.length := by scalar_tac
      simpa [he] using hentries
  · simp [entries]

/-- The production transition preserves every noncombat field. Surviving combat
    records keep attacker/blocked history and reset allocations for the next step. -/
@[step] theorem retain (g : Game) (hcs : g.combat.length ≤ 40)
    (hb : ∀ p, (board g p).length ≤ 40)
    (hu : ∀ player, ∀ p ∈ (board g player).val,
      ∀ q ∈ (board g player).val, p.id = q.id → p = q)
    (hblocks : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.surviving_combat g ⦃ r =>
      r = {g with combat := r.combat} ∧
      r.combat.val.map TwoDeck.combat = entries g g.combat.val ⦄ := by
  unfold Game.surviving_combat
  step with combat_loop g hcs hb hu hblocks as ⟨result, cs, he, hc⟩
  simp_all

end AdvancedSurvivors
