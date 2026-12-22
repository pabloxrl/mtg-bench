import CombatFinish
import CombatReach
import ActivatedRefinement

open Aeneas Aeneas.Std mtg_engine

namespace CombatBlockComplete
open CombatReach CombatInvariant CombatAPI DeploymentAPI CombatMenus

def pairs (cs : List Combat) : List (U8 × U8) := cs.flatMap (fun c => c.blockers.val.map (fun b => (b,c.attacker)))

def Legal (g : Game) (choices : List (U8 × U8)) : Prop :=
  (choices.map Prod.fst).Nodup ∧ ∀ x ∈ choices, Action.Block x.1 x.2 ∈ blockMenu g

/-- All optional blocker-to-attacker maps are constructible incrementally.
    Only blockers must be distinct; targets may repeat, allowing multiple blockers. -/
theorem complete {decks g} (h : ActivatedGlobal.Inv decks g) (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none)
    (choices : List (U8 × U8)) (hl : Legal g choices) :
    Reach Game.apply choices.length g (fun r => ActivatedGlobal.Inv decks r ∧ r.phase = .Block ∧ r.priority_point = none ∧ r.outcome = none ∧
      (pairs r.combat.val).Perm (pairs g.combat.val ++ choices)) := by
  induction choices generalizing g with
  | nil => exact ⟨h,hp,point,ho,by simp⟩
  | cons x xs ih =>
    have hx := hl.2 x (by simp)
    have hnd := List.nodup_cons.mp hl.1
    refine ⟨.Block x.1 x.2,?_⟩
    apply WP.spec_mono (WP.spec_and (ActivatedGlobalDeclarations.block decks g (h ho) ho hp point x.1 x.2 hx)
      (CombatAPI.block g (ActivatedBlock.block_domain (ActivatedGlobal.playerDecks decks) g (h ho).state.live.combat.turn (h ho).state.live.combat.combat ho hp point) x.1 x.2 hx))
    rintro ⟨result,r⟩ ⟨⟨hok,hinv⟩,_,i,c,bs,assigned,combat,hi,hic,hatt,hbs,has,hcombat,rfl⟩
    have hci : g.combat.val[i.val] = c := by simpa [List.getElem?_eq_getElem hi] using hic
    have hflat : (combat.val.flatMap (fun d => d.blockers.val)).Perm
        (g.combat.val.flatMap (fun d => d.blockers.val) ++ [x.1]) := by
      rw [hcombat]
      apply CombatState.flatMap_set_append_perm _ (fun d => d.blockers.val) i.val _ x.1 hi
      simp [hci,hbs]
    have htargets : combat.val.map Combat.attacker = g.combat.val.map Combat.attacker := by
      rw [hcombat,List.map_set]
      have he : (g.combat.val.map Combat.attacker)[i.val]'(by simpa using hi) = c.attacker := by simp [hci]
      rw [← he]
      exact List.set_getElem_self _
    have hpairs : (pairs combat.val).Perm (pairs g.combat.val ++ [x]) := by
      unfold pairs
      rw [hcombat]
      apply CombatState.flatMap_set_append_perm _ (fun d => d.blockers.val.map (fun b => (b,d.attacker)))
        i.val _ x hi
      simp [hci,hbs,hatt]
    have hremain : Legal {g with combat} xs := by
      refine ⟨hnd.2,?_⟩
      intro y hy
      have hyold := hl.2 y (by simp [hy])
      have hyblocks : Action.Block y.1 y.2 ∈ blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (seat g).board.val := by
        simpa [blockMenu] using hyold
      obtain ⟨hel,hunused,htarget⟩ := (block_mem _ _ _ _ _).mp hyblocks
      apply List.mem_append_left
      apply (block_mem _ _ _ _ _).mpr
      refine ⟨by simpa only [seat_at] using hel,?_,?_⟩
      · intro d hd hdb
        have hm : y.1 ∈ combat.val.flatMap (fun d => d.blockers.val) := List.mem_flatMap.mpr ⟨d,hd,hdb⟩
        have hm' := hflat.subset hm
        rcases List.mem_append.mp hm' with hm' | hm'
        · obtain ⟨e,he,hb⟩ := List.mem_flatMap.mp hm'
          exact hunused e he hb
        · have eq : y.1 = x.1 := by simpa using hm'
          exact hnd.1 (eq ▸ List.mem_map.mpr ⟨y,hy,rfl⟩)
      · have hm : y.2 ∈ g.combat.val.map Combat.attacker := by
          obtain ⟨e,he,hid⟩ := htarget
          exact List.mem_map.mpr ⟨e,he,hid⟩
        rw [← htargets] at hm
        exact List.mem_map.mp hm
    refine ⟨hok,?_⟩
    apply mono (ih hinv hp point ho hremain)
    rintro after ⟨hv,hp',point',ho',hpair⟩
    refine ⟨hv,hp',point',ho',?_⟩
    apply hpair.trans
    simpa [List.append_assoc] using hpairs.append_right xs

theorem complete_finish {decks g} (h : ActivatedGlobal.Inv decks g) (hp : g.phase = .Block) (point : g.priority_point = none) (ho : g.outcome = none)
    (choices : List (U8 × U8)) (hl : Legal g choices) :
    Reach Game.apply (choices.length+1) g (fun r => ActivatedGlobal.Inv decks r ∧
      ∃ declared, ActivatedGlobal.Inv decks declared ∧ declared.phase = .Block ∧
        (pairs declared.combat.val).Perm (pairs g.combat.val ++ choices) ∧
        CombatFinish.Started declared r) := by
  apply CombatReach.bind (complete h hp point ho choices hl)
  rintro declared ⟨hv,hp',point',ho',hpair⟩
  refine ⟨.FinishBlocks,?_⟩
  apply WP.spec_mono (WP.spec_and (ActivatedGlobalDeclarations.blocks_done decks declared (hv ho') ho' hp' point') (CombatAPI.finish_blocks declared (ActivatedBlock.block_domain (ActivatedGlobal.playerDecks decks) declared (hv ho').state.live.combat.turn (hv ho').state.live.combat.combat ho' hp' point')))
  rintro ⟨result,r⟩ ⟨⟨hok,hinv⟩,_,he⟩
  exact ⟨hok,hinv,declared,hv,hp',hpair,he⟩

end CombatBlockComplete
