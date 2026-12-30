import CombatReach
import ActivatedRefinement

open Aeneas Aeneas.Std mtg_engine

namespace CombatAttackComplete
open CombatReach CombatInvariant CombatAPI DeploymentAPI CombatMenus OpeningTransition

def EligibleIDs (g : Game) (ids : List U8) : Prop :=
  ∀ id ∈ ids, ∃ p ∈ (seat g).board.val, p.id = id ∧
    ¬(p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37) ∧ p.tapped = false ∧ (p.sick = false ∨ (SpellCharacteristics.grants (Keywords.characteristics p.card.val) p.temporary.grants).haste = true) ∧
    p.id ∉ g.combat.val.map Combat.attacker

theorem set_preserves {α : Type} (xs : List α) (n : Nat) (old fresh q : α)
    (hn : xs[n]? = some old) (hq : q ∈ xs) (hne : q ≠ old) : q ∈ xs.set n fresh := by
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hq
  have hnj : n ≠ j := by
    intro eq
    rw [eq,List.getElem?_eq_getElem hj,he] at hn
    exact hne (Option.some.inj hn)
  have hm := List.getElem_mem (l := xs.set n fresh) (n := j) (by simpa using hj)
  simpa only [List.getElem_set,hnj,↓reduceIte,he] using hm

theorem updated_seat (g : Game) (board : alloc.vec.Vec Permanent) (combat : alloc.vec.Vec Combat) :
    seat {g with seats := g.seats.set (actorIndex g.actor) {seat g with board}, combat} =
      {seat g with board} := by
  cases ha : g.actor <;> simp [seat,OpeningRound.get,actorFin,actorIndex,ha,Array.set_val_eq]

def Declared (before : Game) (ids : List U8) (after : Game) : Prop :=
  after.combat.val.map Combat.attacker = before.combat.val.map Combat.attacker ++ ids ∧
  after.priority_point = some .AfterAttackers ∧ after.actor = after.active ∧ after.phase = .Attack

/-- Every distinct optional list of eligible attackers is expressible, in that
    order, followed by FinishAttacks. The empty list finishes immediately. -/
theorem complete {decks g} (h : ActivatedGlobal.Inv decks g) (hp : g.phase = .Attack) (point : g.priority_point = none) (ho : g.outcome = none)
    (ids : List U8) (hn : ids.Nodup) (he : EligibleIDs g ids) :
    Reach Game.apply (ids.length+1) g (fun r => ActivatedGlobal.Inv decks r ∧ Declared g ids r) := by
  induction ids generalizing g with
  | nil =>
    refine ⟨.FinishAttacks,?_⟩
    apply WP.spec_mono (WP.spec_and (ActivatedGlobalDeclarations.attacks_done decks g (h ho) ho hp point)
      (CombatAPI.finish_attacks g (ActivatedAttack.attack_domain (ActivatedGlobal.playerDecks decks) g (h ho).state.live.combat.turn ho hp point)))
    rintro ⟨result,r⟩ ⟨⟨hok,hinv⟩,_,hr⟩
    refine ⟨hok,hinv,?_⟩
    unfold Declared
    rw [hr]
    simp [hp]
  | cons id ids ih =>
    have hnd := List.nodup_cons.mp hn
    have hel := he id (by simp)
    have hlegal : Action.Attack id ∈ attackMenu g := by
      apply List.mem_append_left
      apply (attack_mem _ _ _).mpr
      obtain ⟨p,hp,id,land,tap,sick,fresh⟩ := hel
      have physical : p.token = none := by
        have plain := (h ho).state.live.combat.turn.state.core.plain.1
        cases actor : g.actor
        · exact plain 0 p (by simpa [seat,OpeningRound.get,actorFin,actorIndex,actor] using hp)
        · exact plain 1 p (by simpa [seat,OpeningRound.get,actorFin,actorIndex,actor] using hp)
      exact ⟨p,by simpa [DeploymentAPI.seat_at] using hp,id,by simpa [physical] using land,tap,
        by simpa [PermanentKeywords.intrinsic,physical] using sick,by simpa using fresh⟩
    refine ⟨.Attack id,?_⟩
    apply WP.spec_mono (WP.spec_and (ActivatedGlobalDeclarations.attack decks g (h ho) ho hp point id hlegal)
      (CombatAPI.attack g (ActivatedAttack.attack_domain (ActivatedGlobal.playerDecks decks) g (h ho).state.live.combat.turn ho hp point) id (h ho).state.live.combat.turn.state.geometry.combat hlegal))
    rintro ⟨result,r⟩ ⟨⟨hok,hinv⟩,_,n,p,board,combat,hnb,hlookup,hid,hboard,hcombat,rfl⟩
    refine ⟨hok,?_⟩
    have hremain : EligibleIDs {g with seats := g.seats.set (actorIndex g.actor) {seat g with board}, combat} ids := by
      intro next hnext
      obtain ⟨q,hq,hqid,hland,ht,hsk,hfresh⟩ := he next (by simp [hnext])
      have hne : next ≠ id := by intro eq; exact hnd.1 (eq ▸ hnext)
      refine ⟨q,?_,hqid,hland,ht,hsk,?_⟩
      · rw [updated_seat,hboard]
        apply set_preserves _ n.val p _ q hlookup hq
        intro eq
        exact hne (hqid.symm.trans ((congrArg Permanent.id eq).trans hid))
      · simpa [hcombat,List.map_append,newCombat,hqid,hne] using hfresh
    have hr := ih hinv hp point ho hnd.2 hremain
    apply mono hr
    intro r ⟨hv,ha⟩
    refine ⟨hv,?_,ha.2⟩
    simpa [Declared,hcombat,List.map_append,newCombat,List.append_assoc] using ha.1

end CombatAttackComplete
