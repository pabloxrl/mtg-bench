import ActivatedCombatLands

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatDamage
open AdvancedResolve AdvancedPreservation

theorem land_iff (card : cards.Card) (supported : card.val < 52) :
    TwoDeck.land card.val ↔ SpellTargets.land (Mana.facts card).card_type = true := by
  have checked : ∀ i : Fin 52, TwoDeck.land i.val ↔
      SpellTargets.land (Mana.facts (Usize.ofNat i.val (by scalar_tac))).card_type = true := by
    intro i
    fin_cases i <;> simp [TwoDeck.land,Mana.facts,Mana.catalog,cards.CATALOG,SpellTargets.land]
  exact checked ⟨card.val,supported⟩

theorem seat_zero {s m r : Seat} {damage : Array U16 240#usize} {dt : Array Bool 240#usize}
    (marked : Marked s m damage) (killed : Killed m r dt)
    (zero : ∀ p ∈ s.board.val, TwoDeck.land p.card.val → p.damage.val = 0)
    (outside : ∀ p ∈ s.board.val, TwoDeck.land p.card.val → CombatMark.amount damage p.id.val = 0) :
    ∀ q ∈ r.board.val, TwoDeck.land q.card.val → q.damage.val = 0 := by
  intro q hq land
  obtain ⟨p,hp,equal,_⟩ := AdvancedPostSeat.survivor_origin marked killed q hq
  have card := congrArg TwoDeck.Permanent.card equal
  have damage := congrArg TwoDeck.Permanent.damage equal
  change q.card.val = p.card.val at card
  change q.damage.val = p.damage.val + CombatMark.amount _ p.id.val at damage
  have pland : TwoDeck.land p.card.val := card ▸ land
  rw [zero p hp pland,outside p hp pland] at damage
  exact damage

theorem zero (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedTightPriority.Domain decks g) (effect : Effect g r) :
    ∀ player, ∀ p ∈ (AdvancedSurvivors.board r player).val,
      TwoDeck.land p.card.val → p.damage.val = 0 := by
  have basic := ActivatedCombatArithmetic.accumulation decks g domain.live
  have zero : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      TwoDeck.land p.card.val → p.damage.val = 0 := by
    intro player p hp land
    have typed := (land_iff p.card (basic.cards player p hp)).mp land
    cases player
    · exact (domain.live.combat.turn.state.core.bounds 0 p hp).2.2
        (by simp [SpellTargets.permanentLand,basic.physical .One p hp,typed])
    · exact (domain.live.combat.turn.state.core.bounds 1 p hp).2.2
        (by simp [SpellTargets.permanentLand,basic.physical .Two p hp,typed])
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,_,_,hm0,hm1,ho0,ho1,state⟩ := effect
  have outside : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      TwoDeck.land p.card.val → CombatMark.amount ledger.damage p.id.val = 0 := by
    intro player p hp land
    have hz := AdvancedNoncombat.zero_damage g p.id (basic.ids player p hp)
      (ActivatedCombatLands.outside g domain.live.combat.turn.state.core.structural.identities
        domain.live.combat.combat player p hp land)
    rw [← hledger] at hz
    have hi : p.id.val < ledger.damage.val.length := by
      have bound := basic.ids player p hp
      rw [Array.property]
      change p.id.val < 240
      omega
    simpa [AdvancedLedger.abstract,CombatMark.amount,List.getElem?_eq_getElem hi] using hz
  have board0 := (hurt_properties g al dl .One).1
  have board1 := (hurt_properties g al dl .Two).1
  simp only [TwoDeck.player] at board0 board1
  have one := seat_zero hm0 ho0 (by rw [board0]; exact zero .One)
    (by rw [board0]; exact outside .One)
  have two := seat_zero hm1 ho1 (by rw [board1]; exact zero .Two)
    (by rw [board1]; exact outside .Two)
  intro player
  cases player
  · simpa [state,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using one
  · simpa [state,AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using two

theorem lands_zero (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedTightPriority.Domain decks g) (effect : Effect g r) :
    ActivatedDamageBound.LandsZero r := by
  have cards := ActivatedAttack.board_cards decks r
    (ActivatedCombatConservation.inventory decks g r domain.live.combat.turn.state.core.structural.inventory effect)
    domain.live.combat.turn.state.core.structural.legacy
  have hz := zero decks g r domain effect
  intro i p hp land
  fin_cases i
  · exact hz .One p hp ((land_iff p.card (cards .One p hp)).mpr (by have h := land; simp only [SpellTargets.permanentLand,Bool.and_eq_true] at h; exact h.2))
  · exact hz .Two p hp ((land_iff p.card (cards .Two p hp)).mpr (by have h := land; simp only [SpellTargets.permanentLand,Bool.and_eq_true] at h; exact h.2))

theorem tight (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedTightPriority.Domain decks g) (effect : Effect g r) :
    ActivatedTightDamage.Tight r := by
  have basic := ActivatedCombatArithmetic.accumulation decks g domain.live
  have afterBasic := AdvancedPreservation.effect_basic_domain effect basic
  have alive := AdvancedEffectFacts.nonlethal effect basic
  have stats := ActivatedCombatResources.temporary decks g r domain effect
  have cards := ActivatedAttack.board_cards decks r
    (ActivatedCombatConservation.inventory decks g r domain.live.combat.turn.state.core.structural.inventory effect)
    domain.live.combat.turn.state.core.structural.legacy
  have hz := zero decks g r domain effect
  have bound : ∀ player, ∀ p ∈ (AdvancedSurvivors.board r player).val, p.damage.val ≤ 24 := by
    intro player p hp
    rcases alive player p hp with land | creature
    · rw [hz player p hp land]; decide
    · have base := (AdvancedPostSeat.toughness_facts p.card (cards player p hp)).2
      have temp : SpellTemporaryBounds.Stats 18 p := by
        cases player
        · exact stats 0 p hp
        · exact stats 1 p hp
      simp [TwoDeck.effectiveToughness,TwoDeck.permanent,afterBasic.physical player p hp,
        afterBasic.counters player p hp] at creature
      simp only [SpellTemporaryBounds.Stats] at temp
      omega
  intro i
  fin_cases i
  · exact bound .One
  · exact bound .Two

#print axioms lands_zero
#print axioms tight
#print axioms land_iff
#print axioms seat_zero
#print axioms zero
end ActivatedCombatDamage
