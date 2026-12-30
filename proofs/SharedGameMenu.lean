import SharedActivatedOuter
import SharedHandOrder
import SharedMenuSafety
import SharedManaMenu
import InteractionGameCastMenu
import InteractionInventory

open Aeneas Aeneas.Std mtg_engine
namespace SharedGameMenu
open InteractionActivation InteractionGameCastMenu OpeningTransition OpeningActions

noncomputable def casts (g : Game) : List Action :=
  SharedHandOrder.menu (seat g).hand.val (pool g) (sorcery g)
    (InteractionTargetPool.targets g) (seat g).hand.length

/-- Actual expanded spell menus retain exact payment/target order, then remove
    choices that violate their typed target filters in the current state. -/
@[step] theorem actions_order (g : Game) (actions : alloc.vec.Vec Action)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (hh : (seat g).hand.length ≤ 40)
    (hhand : ∀ c ∈ (seat g).hand.val, c.val < 60)
    (hcap : actions.length + 40 * 14899584 < Usize.max)
    (hsafe : ∀ a ∈ actions.val, SharedActionFilter.Safe g a) :
    Game.add_spell_actions g actions ⦃ r =>
      r.length ≤ actions.length + (seat g).hand.length * 14899584 ∧
      r.val = (actions.val ++ casts g).filter (SharedActionFilter.legal g) ⦄ := by
  unfold Game.add_spell_actions
  have ht : (if core.option.Option.is_none g.priority_point then do
      let empty ← alloc.vec.Vec.is_empty g.stack
      interaction.PriorityWindow.sorcery_timing g.priority g.actor g.phase empty
    else Result.ok false) = .ok (sorcery g) := by
    simp only [alloc.vec.Vec.is_empty, bind_ok, InteractionPriority.timing_refines]
    cases hp : g.priority_point <;> simp [core.option.Option.is_none, sorcery, hp, Bool.and_assoc]
  dsimp only
  rw [ht]
  simp only [bind_ok]
  step with SharedTargetPool.game_catalog_refines g hb hc as ⟨targets, htargets⟩
  rw [player_index_exact]
  simp only [bind_ok]
  have ha := actor_index_bound g.actor
  step as ⟨mp, hmp⟩
  have hpool : mp = pool g := by
    cases hact : g.actor <;> simpa [pool, actorIndex, TwoDeck.atPlayer, TwoDeck.player, hact] using hmp
  rw [hpool]
  step as ⟨s, hs⟩
  have hseat : s = seat g := hs
  rw [hseat]
  step with WP.spec_and (SharedHandOrder.hand_order (alloc.vec.Vec.deref (seat g).hand) (pool g) (sorcery g) (alloc.vec.Vec.deref targets) actions (by simpa [alloc.vec.Vec.deref] using hh) (by intro c hm; have hc := hhand c (by simpa [alloc.vec.Vec.deref] using hm); omega)
    (by simpa [alloc.vec.Vec.deref, htargets] using SharedTargetPool.targets_bound g hb) hcap)
    (SharedHandCastMenu.hand_casts_refines (alloc.vec.Vec.deref (seat g).hand) (pool g) (sorcery g) (alloc.vec.Vec.deref targets) actions (by simpa [alloc.vec.Vec.deref] using hh) (by intro c hm; have hc := hhand c (by simpa [alloc.vec.Vec.deref] using hm); omega)
    (by simpa [alloc.vec.Vec.deref, htargets] using SharedTargetPool.targets_bound g hb) hcap) as ⟨r,hr,hm,_,members⟩
  simp only [alloc.vec.Vec.deref,Slice.from_val,Slice.length,alloc.vec.Vec.length] at hr
  have safe : ∀ a ∈ r.val, SharedActionFilter.Safe g a := by
    intro a ha
    rcases (members a).mp ha with original | generated
    · exact hsafe a original
    · apply SharedMenuSafety.hand g (pool g) (sorcery g) targets.val (seat g).hand.length a
      simpa only [alloc.vec.Vec.deref,Slice.from_val,Slice.length,alloc.vec.Vec.length] using generated
  step with SharedActionFilter.filters g (alloc.vec.Vec.deref r)
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val,Slice.length] using (show r.length < Usize.max by scalar_tac))
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using safe) hhand ⟨hb,hc,unique⟩ as ⟨filtered,hfiltered⟩
  simp only [alloc.vec.Vec.deref,Slice.from_val] at hfiltered
  constructor
  · change filtered.val.length ≤ _
    rw [hfiltered]
    exact (List.length_filter_le _ _).trans hr
  · have order : r.val = actions.val ++ casts g := by
      simpa only [alloc.vec.Vec.deref,Slice.from_val,Slice.length,alloc.vec.Vec.length,
        htargets,casts] using hm
    rw [hfiltered,order]

noncomputable def priority (g : Game) : List Action :=
  ((InteractionManaMenu.menu (pool g) (seat g).board.val ++ casts g).filter
    (SharedActionFilter.legal g)) ++
    (seat g).board.val.flatMap (SharedActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) ++ [.Pass,.Concede]

@[step] theorem priority_order (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (seat g).board.length ≤ 240) (hac : ∀ p ∈ (seat g).board.val, p.card.val < 60)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 60) :
    Game.priority_actions g ⦃ r => r.length ≤ 1075983602 ∧ r.val = priority g ⦄ := by
  unfold Game.priority_actions
  step with SharedManaMenu.game_catalog_refines g
    (by simpa only [InteractionInventory.actor_seat] using ha)
    (by simpa only [InteractionInventory.actor_seat] using hac) as ⟨mana,hmana⟩
  have order : mana.val = InteractionManaMenu.menu (pool g) (seat g).board.val := by
    simpa only [pool,InteractionInventory.actor_seat] using hmana
  have mb : mana.length ≤ 240 := by
    change mana.val.length ≤ 240
    rw [order]
    exact (InteractionManaMenu.menu_bound _ _).trans ha
  step with actions_order g mana hb hc unique hh hhand (by scalar_tac)
    (fun a ha => SharedMenuSafety.mana g _ _ a (by simpa only [order] using ha))
    as ⟨casts,hbound,hcasts⟩
  step with SharedActivatedOuter.game_refines g casts hb hc ⟨hb,hc,unique⟩ (by scalar_tac)
    as ⟨activated,hactivatedBound,hactivated⟩
  step as ⟨passed,hpassed⟩
  have pb : passed.length ≤ 1075983601 := by
    change passed.val.length ≤ 1075983601
    rw [hpassed,List.length_append,List.length_singleton]
    change activated.val.length + 1 ≤ 1075983601
    simp only [alloc.vec.Vec.length] at hbound mb hh hactivatedBound
    omega
  step as ⟨result,hresult⟩
  refine ⟨?_,?_⟩
  · change result.val.length ≤ 1075983602
    rw [hresult,List.length_append,List.length_singleton]
    change passed.val.length + 1 ≤ 1075983602
    exact Nat.add_le_add_right pb 1
  · simp [priority,hresult,hpassed,hactivated,hcasts,order,List.append_assoc]

#print axioms priority_order
#print axioms actions_order
end SharedGameMenu
