import SharedStable
import ActivatedCombatLands

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatMembership
open AdvancedSurvivors

/-- Declaration eligibility is checked when declaring. Later tap costs do not
    remove an attacker or blocker from combat. Persistent membership records
    live creature identities, rather than requiring them to stay untapped. -/
def Reference (g : Game) (player : Player) (id : Nat) : Prop :=
  ∃ p ∈ (board g player).val, p.id.val = id ∧ SharedStable.land p = false

structure Valid (g : Game) : Prop where
  attackers : ((g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker).Nodup
  attackerRefs : ∀ c ∈ g.combat.val.map TwoDeck.combat, Reference g g.active c.attacker
  blockers : ((g.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers).Nodup
  blockerRefs : ∀ c ∈ g.combat.val.map TwoDeck.combat, ∀ id ∈ c.blockers,
    Reference g (Foundation.other g.active) id
  lengths : ∀ c ∈ g.combat.val.map TwoDeck.combat, c.assigned.length = c.blockers.length
  history : ∀ c ∈ g.combat.val.map TwoDeck.combat, c.blockers ≠ [] → c.blocked = true

theorem empty (g : Game) (empty : g.combat.val = []) : Valid g := by
  constructor <;> simp [empty]

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Valid g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h => empty g h.combat

/-- Old live identities keep their object type even when new tokens were
allocated later. Fresh identities cannot stand in for departed combatants. -/
def Retained (g r : Game) : Prop := ∀ player, ∀ p ∈ (board r player).val,
  p.id.val < g.next_id.val → ∃ q ∈ (board g player).val,
    q.id = p.id ∧ SharedStable.land q = SharedStable.land p

theorem live_reference (g r : Game) (fresh : InteractionIdentity.Fresh g)
    (retained : Retained g r) (player : Player) (id : U8)
    (reference : Reference g player id.val) (living : live r player id = true) :
    Reference r player id.val := by
  unfold live at living
  cases found : (board r player).val.find? (fun p => p.id == id) with
  | none => simp [found] at living
  | some p =>
    have member := List.mem_of_find?_eq_some found
    have equal : p.id = id := by simpa using List.find?_some found
    obtain ⟨old,hold,oldId,nonland⟩ := reference
    have below : p.id.val < g.next_id.val := by
      rw [equal,← oldId]
      apply fresh.below old.id.val
      unfold InteractionIdentity.ids
      cases player
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨old,hold,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨old,hold,rfl⟩)
    obtain ⟨q,hq,ids,kind⟩ := retained player p member below
    have same : q = old := ActivatedCombatLands.global_unique g fresh player player q old hq hold
      (UScalar.eq_of_val_eq (by rw [ids,equal,oldId]))
    exact ⟨p,member,by rw [equal],by rw [← kind,same]; exact nonland⟩

theorem attacker_sublist (g : Game) (cs : List Combat) :
    ((entries g cs).map TwoDeck.Combat.attacker).Sublist
      ((cs.map TwoDeck.combat).map TwoDeck.Combat.attacker) := by
  simpa [entries,entry,TwoDeck.combat,List.map_map,Function.comp_def] using
    ((List.filter_sublist (p := fun c : Combat => live g g.active c.attacker) (l := cs)).map (fun c => c.attacker.val))

theorem blocker_sublist (g : Game) (cs : List Combat) :
    ((entries g cs).flatMap TwoDeck.Combat.blockers).Sublist
      ((cs.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers) := by
  induction cs with
  | nil => simp [entries]
  | cons c cs ih =>
    have blocks := (List.filter_sublist (p := live g (Foundation.other g.active)) (l := c.blockers.val)).map UScalar.val
    cases living : live g g.active c.attacker
    · simpa [entries,living,TwoDeck.combat] using
        ih.trans (List.sublist_append_right (c.blockers.val.map UScalar.val) _)
    · simpa [entries,entry,Blockers,living,TwoDeck.combat] using blocks.append ih

theorem pruned (g r : Game) (valid : Valid g) (fresh : InteractionIdentity.Fresh g)
    (retained : Retained g r) (active : r.active = g.active)
    (shape : r.combat.val.map TwoDeck.combat = entries r g.combat.val) : Valid r := by
  constructor
  · rw [shape]
    exact (attacker_sublist r g.combat.val).nodup valid.attackers
  · intro c member
    rw [shape] at member
    obtain ⟨old,hm,rfl⟩ := List.mem_map.mp member
    have oldMember := (List.mem_filter.mp hm).1
    have living := (List.mem_filter.mp hm).2
    have reference := valid.attackerRefs (TwoDeck.combat old) (List.mem_map.mpr ⟨old,oldMember,rfl⟩)
    change Reference r r.active old.attacker.val
    rw [active] at living ⊢
    exact live_reference g r fresh retained g.active old.attacker reference living
  · rw [shape]
    exact (blocker_sublist r g.combat.val).nodup valid.blockers
  · intro c member id hid
    rw [shape] at member
    obtain ⟨old,hm,rfl⟩ := List.mem_map.mp member
    have oldMember := (List.mem_filter.mp hm).1
    obtain ⟨bid,hbid,rfl⟩ := List.mem_map.mp hid
    have was := (List.mem_filter.mp hbid).1
    have living := (List.mem_filter.mp hbid).2
    have reference := valid.blockerRefs (TwoDeck.combat old)
      (List.mem_map.mpr ⟨old,oldMember,rfl⟩) bid.val (List.mem_map.mpr ⟨bid,was,rfl⟩)
    rw [active] at living ⊢
    exact live_reference g r fresh retained (Foundation.other g.active) bid reference living
  · intro c member
    rw [shape] at member
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp member
    simp [entry]
  · intro c member nonempty
    rw [shape] at member
    obtain ⟨old,hm,rfl⟩ := List.mem_map.mp member
    apply valid.history (TwoDeck.combat old) (List.mem_map.mpr ⟨old,(List.mem_filter.mp hm).1,rfl⟩)
    intro nil
    apply nonempty
    have empty : old.blockers.val = [] := by simpa only [TwoDeck.combat,List.map_eq_nil_iff] using nil
    simp [entry,Blockers,empty]


#print axioms initialized
#print axioms live_reference
#print axioms pruned
end SharedCombatMembership
