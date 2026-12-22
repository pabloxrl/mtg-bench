import ActivatedDamageDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageBridge

/-- Both target specifications describe the same extracted target check. -/
theorem legal (g : Game) (target : Target) (ready : SpellTargets.Ready g) :
    InteractionTargets.legal g target = SpellTargets.legal g .AnyTarget target := by
  obtain ⟨r,actual,old,new⟩ := InteractionEffects.exact_result _ _ (WP.spec_and
    (InteractionTargets.legal_refines g target ready.bound ready.cards ready.unique)
    (SpellTargets.damage_target_refines g target ready))
  exact old.symm.trans new

theorem effect (g r : Game) (target : Target) (amount : U16)
    (ready : SpellTargets.Ready g) (h : InteractionCreatureTargets.Effect g target amount r) :
    SpellDamage.Effect g target amount r := by
  cases target with
  | Player p => exact h
  | Creature id =>
    have eq := legal g (.Creature id) ready
    simpa only [InteractionCreatureTargets.Effect,SpellDamage.Effect,eq] using h

theorem dead (p : Permanent) (registered : p.card.val < 52) (dt : Array Bool 80#usize) :
    AdvancedDeaths.dead dt p = SpellStateBased.dead dt p := by
  have land : ∀ card : cards.Card, card.val < 52 →
      (card.val == 0 || card.val == 7 || card.val == 19 || card.val == 37) =
        SpellTargets.land (Mana.facts card).card_type := by
    have checked : ∀ i : Fin 52,
        (i.val == 0 || i.val == 7 || i.val == 19 || i.val == 37) =
          SpellTargets.land (Mana.facts (Usize.ofNat i.val (by scalar_tac))).card_type := by
      intro i
      fin_cases i <;> simp [Mana.facts,Mana.catalog,cards.CATALOG,SpellTargets.land]
    intro card bound
    exact checked ⟨card.val,bound⟩
  simp only [AdvancedDeaths.dead,SpellStateBased.dead,land p.card registered]

theorem survivors (ps : List Permanent) (dt : Array Bool 80#usize)
    (cards : ∀ p ∈ ps, p.card.val < 52) :
    AdvancedDeaths.survivors dt ps = SpellStateBased.survivors dt ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have head := dead p (cards p (by simp)) dt
    have tail := ih (fun q hq => cards q (List.mem_cons_of_mem p hq))
    simpa only [AdvancedDeaths.survivors,SpellStateBased.survivors,List.filter_cons,head,tail]
      using congrArg (fun xs => if !(SpellStateBased.dead dt p) then p :: xs else xs) tail

theorem deaths (ps : List Permanent) (dt : Array Bool 80#usize)
    (cards : ∀ p ∈ ps, p.card.val < 52) :
    AdvancedDeaths.deaths dt ps = SpellStateBased.deaths dt ps := by
  have filtered : ps.filter (AdvancedDeaths.dead dt) = ps.filter (SpellStateBased.dead dt) := by
    apply List.filter_congr
    intro p hp
    exact dead p (cards p hp) dt
  exact congrArg (List.map Permanent.card) filtered

theorem removed (s r : Seat) (h : InteractionResolutionState.Removed s r)
    (cards : ∀ p ∈ s.board.val, p.card.val < 52) : SpellPost.Removed s r := by
  exact ⟨h.1,h.2.1,h.2.2.1,by simpa only [deaths s.board.val _ cards] using h.2.2.2.1,
    by simpa only [survivors s.board.val _ cards] using h.2.2.2.2⟩

theorem post (g pruned : Game) (spell : StackSpell) (h : InteractionResolutionState.Post g spell pruned)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52) :
    SpellPost.Post g spell pruned := by
  obtain ⟨grave,s0,s1,hgrave,h0,h1,frame,combat⟩ := h
  refine ⟨grave,s0,s1,hgrave,removed _ _ h0 ?_,removed _ _ h1 ?_,frame,combat⟩
  all_goals cases controller : spell.controller <;>
    simp [SpellPost.seated,InteractionResolutionState.seated,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]
  all_goals first | exact cards 0 | exact cards 1

#print axioms legal
#print axioms effect
#print axioms post
end ActivatedDamageBridge
