import AdvancedEvents
import InteractionCreatureDamage

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatDamage
open AdvancedLedger AdvancedEvents

@[step] theorem creature (ledger : DamageLedger) (controller : Usize) (target : U8)
    (source : keywords.Keywords) (amount : U16) (bound : Nat)
    (player : controller.val < 2) (identity : target.val < 240)
    (before : Bounded (abstract ledger) bound) (room : bound + amount.val ≤ 65535) :
    DamageLedger.creature ledger controller target source amount ⦃ r =>
      abstract r = AdvancedLedger.creature (abstract ledger) controller.val target.val
        source.deathtouch source.lifelink amount.val ∧
      Bounded (abstract r) (bound + amount.val) ⦄ := by
  have damage := get_bound before.1 target.val
  have gain := get_bound before.2.1 controller.val
  have damageIndex : target.val < ledger.damage.val.length := by simpa using identity
  have gainIndex : controller.val < ledger.gain.val.length := by simpa using player
  have damageValue : (ledger.damage.val[target.val]!).val ≤ bound := by
    simpa [abstract,List.getElem?_eq_getElem damageIndex] using damage
  have gainValue : (ledger.gain.val[controller.val]!).val ≤ bound := by
    simpa [abstract,List.getElem?_eq_getElem gainIndex] using gain
  step with creature_refines ledger controller target source amount player identity (by omega)
    (by cases source.lifelink <;> simp_all <;> omega) as ⟨r,result⟩
  refine ⟨result,?_⟩
  rw [result]
  exact event_bound (abstract ledger)
    (.creature controller.val target.val source.deathtouch source.lifelink amount.val) bound before

/-- The actual target replacement runs before all ledger consequences. The
same reduced amount controls marked damage, lifelink and deathtouch. -/
@[step] theorem prevented (ledger : DamageLedger) (controller : Usize)
    (target : Permanent) (source : keywords.Keywords) (amount : U16) (bound : Nat)
    (player : controller.val < 2) (identity : target.id.val < 240)
    (registered : target.card.val < 60)
    (before : Bounded (abstract ledger) bound) (room : bound + amount.val ≤ 65535) :
    (do let dealt ← Permanent.damage_after_prevention target amount
        DamageLedger.creature ledger controller target.id source dealt) ⦃ r =>
      abstract r = AdvancedLedger.creature (abstract ledger) controller.val target.id.val
        source.deathtouch source.lifelink (InteractionCreatureDamage.dealt target amount).val ∧
      Bounded (abstract r) (bound + amount.val) ⦄ := by
  rw [InteractionCreatureDamage.prevention target amount registered]
  simp only [bind_ok]
  have reduced := InteractionCreatureDamage.dealt_bound target amount
  apply WP.spec_mono (creature ledger controller target.id source
    (InteractionCreatureDamage.dealt target amount) bound player identity before (by omega))
  intro r result
  exact ⟨result.1,bounded_mono result.2 (by omega)⟩

#print axioms creature
#print axioms prevented
end SharedCombatDamage
