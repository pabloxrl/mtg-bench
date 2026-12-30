import AdvancedPrunedEntries
import AdvancedGameDomain
import SpellResourceCombat

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedCombatData
open AdvancedResolve AdvancedClock AdvancedEffectFacts AdvancedPrunedEntries

def Frame (g r : Game) : Prop :=
  r = {g with seats := r.seats,actor := g.active,phase := .Damage,combat := r.combat,
              first_damage_step := r.first_damage_step,early_participants := r.early_participants,outcome := r.outcome}

/-- Properties shared by intermediate combat states, including states between
    allocation and state-based actions that are not public API boundaries. -/
structure Data (decks : TwoDeck.Player → cards.Deck) (g r : Game) : Prop where
  frame : Frame g r
  seats : ∀ p, TwoDeck.seatValid (decks (TwoDeck.player p)) (TwoDeck.seat (seatAt r p))
  ids : ∀ p, ((seatAt r p).board.val.map (fun q => q.id.val)).Sublist
    ((seatAt g p).board.val.map (fun q => q.id.val))
  budget : DeploymentState.Budget (TwoDeck.abstract r)
  resources : SpellResource.Budget r
  active_life : (seatAt g g.active).life.val ≤ (seatAt r g.active).life.val
  origins : Origins g r
  plain : DeploymentPlain.Plain r

theorem empty_stack {decks g} (h : CombatInvariant.Inv decks g)
    (phase : g.phase = .Block ∨ g.phase = .Damage) (point : g.priority_point = none) :
    g.stack.val = [] := by
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩
  have he := empty ⟨by rcases phase with hp | hp <;> simp [TwoDeck.abstract, TwoDeck.phase, hp],
    by rcases phase with hp | hp <;> simp [TwoDeck.abstract, TwoDeck.phase, hp],
    by simp [TwoDeck.abstract, point]⟩
  exact List.map_eq_nil_iff.mp he

theorem initialized {decks g r} (h : CombatInvariant.Inv decks g)
    (empty : g.stack.val = [])
    (hr : r = {AdvancedGameDomain.prepare g with early_participants := r.early_participants, first_damage_step := !r.early_participants.val.isEmpty}) :
    Data decks g r := by
  rw [hr]
  refine ⟨?_,?_,?_,h.budget,SpellResourceAllocation.seats_eq _ _ h.resources rfl,le_rfl,?_,h.plain⟩
  · unfold Frame
    rfl
  · intro p
    simpa [TwoDeck.abstract, seatAt, empty] using h.valid.1 (TwoDeck.player p)
  · intro p
    exact List.Sublist.refl _
  · intro player q hq
    exact ⟨q,hq,DeclarationAttributes.refl q⟩

theorem effect {decks g before after} (h : Data decks g before)
    (hd : AdvancedResolve.Domain before) (he : Effect before after)
    (hl : ∀ p, (seatAt after p).life.val ≤ 40000)
    (htough : ∀ player, ∀ p ∈ (AdvancedSurvivors.board before player).val,
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 241)
    (ho : ∀ player, ∀ p ∈ (AdvancedSurvivors.board before player).val,
      AdvancedStepDomain.Land p → AdvancedNoncombat.Outside before p.id) : Data decks g after := by
  have ha : before.active = g.active := by rw [h.frame]
  refine ⟨?_,seats_valid he hd h.seats hl htough ho,?_,AdvancedEffectFacts.budget he h.budget,SpellResourceCombat.preserves h.resources he,?_,?_,?_⟩
  · unfold Frame
    rw [AdvancedEffectFacts.frame he,h.frame]
  · intro p
    exact (AdvancedEffectFacts.ids he p).trans (h.ids p)
  · have hb := AdvancedEffectFacts.active_life he
    rw [ha] at hb
    exact h.active_life.trans hb
  · intro player q hq
    obtain ⟨p,hp,hpq⟩ := AdvancedEffectFacts.origin he player q hq
    obtain ⟨old,hold,hop⟩ := h.origins player p hp
    exact ⟨old,hold,hop.trans (declaration hpq)⟩
  · have basic := AdvancedPreservation.effect_basic_domain he hd.toDomain
    exact DeploymentPlain.of_players after (fun player p hp =>
      ⟨basic.physical player p hp,basic.counters player p hp⟩)

theorem pruned {decks g first second} (h : Data decks g first)
    (hr : AdvancedAdvance.Pruned first second) : Data decks g second := by
  rw [hr.1]
  refine ⟨?_,h.seats,h.ids,h.budget,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.active_life,h.origins,h.plain⟩
  unfold Frame
  rw [h.frame]
  rfl

theorem damage_actor {decks g} (h : CombatInvariant.Inv decks g) (hp : g.phase = .Damage) (point : g.priority_point = none) :
    g.actor = g.active := by
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h14,_,_,_,_,_,_,_⟩
  have he := (h14 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
    (by simp [TwoDeck.abstract,TwoDeck.phase,hp])).2
  have hn : TwoDeck.player g.actor = TwoDeck.player g.active := by
    simpa [TwoDeck.abstract,TwoDeck.phase,hp,point] using he
  cases ha : g.actor <;> cases hb : g.active <;> simp_all [TwoDeck.player]

theorem current {decks g} (h : CombatInvariant.Inv decks g) (hp : g.phase = .Damage) (point : g.priority_point = none) : Data decks g g := by
  have ha := damage_actor h hp point
  have empty := empty_stack h (Or.inr hp) point
  refine ⟨?_,?_,?_,h.budget,SpellResourceAllocation.seats_eq _ _ h.resources rfl,le_rfl,?_,h.plain⟩
  · unfold Frame
    cases g
    simp_all
  · intro p
    simpa [TwoDeck.abstract, seatAt, empty] using h.valid.1 (TwoDeck.player p)
  · intro p
    exact List.Sublist.refl _
  · intro player q hq
    exact ⟨q,hq,DeclarationAttributes.refl q⟩

theorem combat {decks g r} (h : Data decks g r) (cs : alloc.vec.Vec Combat) :
    Data decks g {r with combat := cs} := by
  refine ⟨?_,h.seats,h.ids,h.budget,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.active_life,h.origins,h.plain⟩
  unfold Frame
  rw [h.frame]

end AdvancedCombatData
