import InteractionResolutionDomain
import InteractionResolutionFrames
import InteractionLandDamage
import AdvancedPostSeat

open Aeneas Aeneas.Std mtg_engine
namespace InteractionDamageBoard
open InteractionResolutionState

theorem unique {decks g} (h : DeploymentInvariant.Inv decks g) : (InteractionIdentity.ids g).Nodup := by
  simpa [TwoDeck.abstract,TwoDeck.boardIds,TwoDeck.seat,TwoDeck.permanent,
    TwoDeck.atPlayer,InteractionIdentity.ids,List.map_map,Function.comp_def] using h.valid.2.1

theorem lands {decks g} (h : DeploymentInvariant.Inv decks g) : InteractionLandDamage.Lands g := by
  intro p member land
  have domain := CombatSnapshot.domain h
  rcases List.mem_append.mp member with member | member
  · exact domain.marked_bound .One p member
  · exact domain.marked_bound .Two p member

/-- State-based removal leaves only supported nonlethal creatures; legal target
    effects preserve land marks and every surviving object's immutable identity. -/
theorem boards {decks g rest spell targets first second after pruned}
    (h : DeploymentInvariant.Inv decks g)
    (effect : InteractionEffects.Effects (InteractionStack.popped g rest) targets first second after)
    (post : Post after spell pruned)
    (stable : ∀ p ∈ pruned.seats[0].board.val ++ pruned.seats[1].board.val,
      AdvancedDeaths.dead (Array.repeat 240#usize false) p = false) :
    ∀ player, ∀ p ∈ (TwoDeck.atPlayer pruned.seats (TwoDeck.player player)).board.val,
      p.card.val < 52 ∧ p.damage.val ≤ 240 ∧
        (TwoDeck.land p.card.val ∨ (p.damage.val : Int) < TwoDeck.effectiveToughness (TwoDeck.permanent p)) := by
  have physical : ∀ p ∈ InteractionLandDamage.board (InteractionStack.popped g rest), p.token = none := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (DeploymentInvariant.plain_at h .One p hp).1
    · exact (DeploymentInvariant.plain_at h .Two p hp).1
  have landmarks := InteractionLandDamage.effects effect (unique (g := g) h) physical (lands (g := g) h)
  have domain := CombatSnapshot.domain h
  intro player p member
  obtain ⟨old,origin,shape⟩ := InteractionResolutionFrames.origin effect post player p member
  have card : old.card.val = p.card.val := congrArg TwoDeck.Permanent.card shape
  have token := congrArg TwoDeck.Permanent.token shape
  have counter := congrArg TwoDeck.Permanent.plusOneCounters shape
  simp only [InteractionEffectFrames.shape,TwoDeck.permanent] at token counter
  have physicalP : p.token = none := token ▸ domain.physical player old origin
  have countersP : p.plus_one_counters.val = 0 := counter ▸ domain.counters player old origin
  have supported : p.card.val < 52 := by
    rw [← card]
    exact domain.cards player old origin
  have alive := stable p (by
    cases player
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member)
  have toughness := AdvancedPostSeat.toughness_facts p.card supported
  have nonlethal : TwoDeck.land p.card.val ∨ (p.damage.val : Int) < TwoDeck.effectiveToughness (TwoDeck.permanent p) := by
    simp only [AdvancedDeaths.dead,physicalP,Bool.and_eq_false_iff,Bool.not_eq_false',
      Bool.or_eq_false_iff,decide_eq_false_iff_not,not_le] at alive
    rcases alive with land | survived
    · left; simpa [TwoDeck.land,or_assoc] using land
    · right
      have less := survived.1
      simp [PermanentToughness.effective,PermanentToughness.printed,physicalP,countersP,toughness.1] at less
      simp [TwoDeck.effectiveToughness,TwoDeck.permanent,physicalP,countersP]
      omega
  refine ⟨supported,?_,nonlethal⟩
  rcases nonlethal with land | creature
  · apply landmarks p ?_ land
    have origin := ((InteractionResolutionFrames.post post).2 player).2.2.2.subset member
    cases player
    · exact List.mem_append_left _ origin
    · exact List.mem_append_right _ origin
  · have temp := DeploymentInvariant.temporary_at h player old origin
    have same := congrArg TwoDeck.Permanent.temporaryToughness shape
    simp only [InteractionEffectFrames.shape,TwoDeck.permanent] at same
    simp only [SpellTemporaryBounds.Stats] at temp
    simp [TwoDeck.effectiveToughness,TwoDeck.permanent,physicalP,countersP] at creature
    omega

theorem ids {g rest spell targets first second after pruned}
    (effect : InteractionEffects.Effects (InteractionStack.popped g rest) targets first second after)
    (post : Post after spell pruned) :
    (InteractionIdentity.ids pruned).Sublist (InteractionIdentity.ids g) := by
  have frame := InteractionResolutionFrames.post post
  have zero := (((frame.2 .One).2.2.2).map (fun p => p.id.val))
  have one := (((frame.2 .Two).2.2.2).map (fun p => p.id.val))
  have subset : (InteractionIdentity.ids pruned).Sublist (InteractionIdentity.ids after) := zero.append one
  have same := InteractionLandDamage.ids_same (InteractionEffectFrames.effects effect)
  rw [same] at subset
  exact subset

end InteractionDamageBoard
