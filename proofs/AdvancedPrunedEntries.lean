import AdvancedEffectFacts
import CombatInvariant
import AdvancedSurvivors
import AdvancedSurvivorRelations

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedPrunedEntries
open AdvancedSurvivors AdvancedEffectFacts CombatInvariant

/-- Pruning resets allocation counters. Declaration validity depends on identity,
    tapped/sick flags, haste and vigilance; power, toughness and flying may change. -/
def DeclarationAttributes (p q : Permanent) : Prop :=
  p.id = q.id ∧ p.card = q.card ∧ p.tapped = q.tapped ∧ p.sick = q.sick ∧
  p.temporary.grants.vigilance = q.temporary.grants.vigilance ∧
  p.temporary.grants.haste = q.temporary.grants.haste

theorem DeclarationAttributes.refl (p : Permanent) : DeclarationAttributes p p :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem DeclarationAttributes.trans {p q r : Permanent}
    (h : DeclarationAttributes p q) (j : DeclarationAttributes q r) : DeclarationAttributes p r :=
  ⟨h.1.trans j.1,h.2.1.trans j.2.1,h.2.2.1.trans j.2.2.1,
    h.2.2.2.1.trans j.2.2.2.1,h.2.2.2.2.1.trans j.2.2.2.2.1,h.2.2.2.2.2.trans j.2.2.2.2.2⟩

theorem declaration {p q : Permanent} (h : SameAttributes p q) : DeclarationAttributes p q :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    congrArg keywords.Keywords.vigilance h.2.2.2.2.2.2,
    congrArg keywords.Keywords.haste h.2.2.2.2.2.2⟩

def Origins (g r : Game) : Prop := ∀ player, ∀ q ∈ (board r player).val,
  ∃ p ∈ (board g player).val, DeclarationAttributes p q

theorem live_attributes {decks g r} (h : Inv decks g) (ho : Origins g r)
    (player : Player) (p : Permanent) (hp : p ∈ (board g player).val)
    (hl : live r player p.id = true) :
    ∃ q ∈ (board r player).val, DeclarationAttributes p q := by
  unfold live at hl
  cases hf : (board r player).val.find? (fun q => q.id == p.id) with
  | none => simp [hf] at hl
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hi : q.id = p.id := by simpa using List.find?_some hf
    obtain ⟨old,hold,ha⟩ := ho player q hq
    have he : old = p := board_id_unique h player old p hold hp (ha.1.trans hi)
    exact ⟨q,hq,he ▸ ha⟩

/-- Each retained group refers only to living creatures with the same static
    characteristics and blocking history; both allocation counters are reset. -/
theorem entry_valid_preserving {decks g r} (h : Inv decks g) (ho : Origins g r)
    (ha : r.active = g.active) (attack_phase : r.phase = .Attack → g.phase = .Attack)
    (old : Combat) (hold : old ∈ g.combat.val) (hl : live r r.active old.attacker = true) :
    CombatState.Entry (TwoDeck.abstract r) (entry r old) := by
  have he := CombatState.entries h.valid (TwoDeck.combat old) (List.mem_map.mpr ⟨old,hold,rfl⟩)
  obtain ⟨⟨a,ham,haid,hal,hat,has,_⟩,hlen,hblocked,hblocks,oldattack,_⟩ := he
  obtain ⟨p,hpm,rfl⟩ := List.mem_map.mp ham
  have hid : p.id = old.attacker := by
    change p.id.val = old.attacker.val at haid
    scalar_tac
  have hlp : live r g.active p.id = true := by simpa [ha,hid] using hl
  obtain ⟨q,hqm,⟨hqi,hqc,hqt,hqs,hqv,hqh⟩⟩ := live_attributes h ho g.active p hpm hlp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine ⟨TwoDeck.permanent q,?_,?_,?_,?_,?_,?_⟩
    · exact List.mem_map.mpr ⟨q,by simpa [TwoDeck.abstract,board,ha] using hqm,rfl⟩
    · change q.id.val = old.attacker.val
      rw [← hqi,hid]
    · change ¬ TwoDeck.land q.card.val
      rw [← hqc]
      exact hal
    · change q.tapped = !(TwoDeck.vigilance q.card.val || q.temporary.grants.vigilance)
      rw [← hqt,← hqc,← hqv]
      exact hat
    · change q.sick = false ∨ (TwoDeck.haste q.card.val || q.temporary.grants.haste) = true
      rw [← hqs,← hqc,← hqh]
      exact has
    · simp [entry,List.sum_replicate]
  · simp [entry]
  · intro hn
    have hne : old.blockers.val ≠ [] := by
      intro hempty
      apply hn
      simp [entry,Blockers,hempty]
    exact hblocked (by simpa [TwoDeck.combat] using hne)
  · intro id hi
    obtain ⟨bid,hbid,hval⟩ := List.mem_map.mp hi
    have hmem := (List.mem_filter.mp hbid).1
    have hlive := (List.mem_filter.mp hbid).2
    have hbidNat : bid.val ∈ (TwoDeck.combat old).blockers := List.mem_map.mpr ⟨bid,hmem,rfl⟩
    obtain ⟨b,hbm,hbi,hbl,hbt⟩ := hblocks bid.val hbidNat
    have hother : TwoDeck.other (TwoDeck.player g.active) = TwoDeck.player (Foundation.other g.active) := by cases g.active <;> rfl
    simp only [TwoDeck.abstract,TwoDeck.seat,hother] at hbm
    obtain ⟨braw,hbr,rfl⟩ := List.mem_map.mp hbm
    have hbidRaw : braw.id = bid := by
      change braw.id.val = bid.val at hbi
      scalar_tac
    have hlb : live r (Foundation.other g.active) braw.id = true := by simpa [ha,hbidRaw] using hlive
    obtain ⟨br,hbrm,⟨hri,hrc,hrt,hrs,hrv,hrh⟩⟩ := live_attributes h ho (Foundation.other g.active) braw hbr hlb
    refine ⟨TwoDeck.permanent br,?_,?_,?_,?_⟩
    · simp only [TwoDeck.abstract,TwoDeck.seat,ha,hother]
      exact List.mem_map.mpr ⟨br,hbrm,rfl⟩
    · change br.id.val = id
      rw [← hri,hbidRaw]
      exact hval
    · change ¬ TwoDeck.land br.card.val
      rw [← hrc]
      exact hbl
    · change br.tapped = false
      rw [← hrt]
      exact hbt
  · intro phase
    have raw : r.phase = .Attack := by cases hp : r.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase]
    have declared := oldattack (by simp [TwoDeck.abstract,TwoDeck.phase,attack_phase raw])
    have blocks : old.blockers.val = [] := List.map_eq_nil_iff.mp declared.1
    exact ⟨by simp [entry,Blockers,blocks],declared.2.1,by simp [entry]⟩
  · intro phase
    simp [entry,List.sum_replicate]

theorem entry_valid {decks g r} (h : Inv decks g) (ho : Origins g r)
    (ha : r.active = g.active) (hp : r.phase = .Damage)
    (old : Combat) (hold : old ∈ g.combat.val) (hl : live r r.active old.attacker = true) :
    CombatState.Entry (TwoDeck.abstract r) (entry r old) := by
  apply entry_valid_preserving h ho ha (by simp [hp]) old hold hl

theorem retained_preserving {decks g r} (h : Inv decks g) (ho : Origins g r)
    (ha : r.active = g.active) (attack_phase : r.phase = .Attack → g.phase = .Attack)
    (he : r.combat.val.map TwoDeck.combat = entries r g.combat.val) :
    (∀ c ∈ (TwoDeck.abstract r).combat, CombatState.Entry (TwoDeck.abstract r) c) ∧
    ((TwoDeck.abstract r).combat.map TwoDeck.Combat.attacker).Nodup ∧
    ((TwoDeck.abstract r).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
  have hna : ((TwoDeck.abstract g).combat.map TwoDeck.Combat.attacker).Nodup := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha,_⟩
    exact ha
  have hnb : ((TwoDeck.abstract g).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩
    exact hb
  change (∀ c ∈ r.combat.val.map TwoDeck.combat, CombatState.Entry (TwoDeck.abstract r) c) ∧ _
  refine ⟨?_,?_,?_⟩
  · intro c hc
    rw [he] at hc
    simp only [entries,List.mem_map,List.mem_filter] at hc
    obtain ⟨old,⟨hold,hl⟩,rfl⟩ := hc
    exact entry_valid_preserving h ho ha attack_phase old hold hl
  · change ((r.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker).Nodup
    rw [he]
    apply (AdvancedSurvivorRelations.attacker_ids r g.combat.val).nodup
    simpa [TwoDeck.abstract,TwoDeck.combat,List.map_map,Function.comp_def] using hna
  · change ((r.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers).Nodup
    rw [he]
    apply (AdvancedSurvivorRelations.blocker_ids r g.combat.val).nodup
    simpa [TwoDeck.abstract,TwoDeck.combat,List.flatMap_map,Function.comp_def] using hnb

theorem retained {decks g r} (h : Inv decks g) (ho : Origins g r)
    (ha : r.active = g.active) (hp : r.phase = .Damage)
    (he : r.combat.val.map TwoDeck.combat = entries r g.combat.val) :
    (∀ c ∈ (TwoDeck.abstract r).combat, CombatState.Entry (TwoDeck.abstract r) c) ∧
    ((TwoDeck.abstract r).combat.map TwoDeck.Combat.attacker).Nodup ∧
    ((TwoDeck.abstract r).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
  exact retained_preserving h ho ha (by simp [hp]) he

end AdvancedPrunedEntries
