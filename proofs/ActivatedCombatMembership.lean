import ActivatedTurnDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatMembership
open AdvancedSurvivors

/-- Declaration eligibility is checked when declaring. Later tap costs do not
    remove an attacker or blocker from combat. Persistent membership records
    live creature identities, rather than requiring them to stay untapped. -/
def Reference (g : Game) (player : Player) (id : Nat) : Prop :=
  ∃ p ∈ (board g player).val, p.id.val = id ∧ ¬ TwoDeck.land p.card.val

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

theorem live_reference (g r : Game) (fresh : InteractionIdentity.Fresh g)
    (retained : SpellObjects.Retained g r) (player : Player) (id : U8)
    (reference : Reference g player id.val) (living : live r player id = true) :
    Reference r player id.val := by
  unfold live at living
  cases found : (board r player).val.find? (fun p => p.id == id) with
  | none => simp [found] at living
  | some p =>
    have member := List.mem_of_find?_eq_some found
    have equal : p.id = id := by simpa using List.find?_some found
    have oldKeys : (board r player).val.map SpellObjects.key |>.Sublist ((board g player).val.map SpellObjects.key) := by
      cases player
      · exact retained 0
      · exact retained 1
    have oldMember := oldKeys.subset (List.mem_map.mpr ⟨p,member,rfl⟩)
    obtain ⟨q,hq,key⟩ := List.mem_map.mp oldMember
    obtain ⟨old,hold,oldId,nonland⟩ := reference
    have ids : q.id = old.id := by
      have first := congrArg Prod.fst key
      simp only [SpellObjects.key] at first
      apply UScalar.eq_of_val_eq
      rw [first,equal,oldId]
    have unique : ∀ a ∈ (board g player).val, ∀ b ∈ (board g player).val, a.id = b.id → a = b := by
      cases player
      · exact ActivatedDomain.unique g fresh 0
      · exact ActivatedDomain.unique g fresh 1
    have same := unique q hq old hold ids
    have card := congrArg Prod.snd key
    simp only [SpellObjects.key,same] at card
    exact ⟨p,member,by rw [equal],by simpa only [← card] using nonland⟩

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
    (retained : SpellObjects.Retained g r) (active : r.active = g.active)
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

theorem reference_extended (g r : Game) (player : Player) (id : Nat)
    (objects : ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SpellObjects.key).Sublist
      (r.seats.val[i.val].board.val.map SpellObjects.key))
    (before : Reference g player id) : Reference r player id := by
  obtain ⟨p,hp,hid,nonland⟩ := before
  have extension : ((board g player).val.map SpellObjects.key).Sublist ((board r player).val.map SpellObjects.key) := by
    cases player
    · exact objects 0
    · exact objects 1
  obtain ⟨q,hq,key⟩ := List.mem_map.mp (extension.subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have ids := congrArg Prod.fst key
  have cards := congrArg Prod.snd key
  simp only [SpellObjects.key] at ids cards
  exact ⟨q,hq,ids.trans hid,by simpa only [cards] using nonland⟩

theorem extended (g r : Game) (valid : Valid g)
    (frame : ActivatedResourceFrames.Frame g r) : Valid r := by
  constructor
  · simpa only [frame.combat] using valid.attackers
  · intro c member
    rw [frame.combat] at member
    rw [frame.active]
    exact reference_extended g r g.active c.attacker frame.objects (valid.attackerRefs c member)
  · simpa only [frame.combat] using valid.blockers
  · intro c member id hid
    rw [frame.combat] at member
    rw [frame.active]
    exact reference_extended g r (Foundation.other g.active) id frame.objects (valid.blockerRefs c member id hid)
  · simpa only [frame.combat] using valid.lengths
  · simpa only [frame.combat] using valid.history

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (combat : Valid g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply WP.spec_mono (ActivatedPriorityActions.accepted_nonpass decks g domain.state.core priority live action member notpass)
  exact fun r h => ⟨h.1,extended g r.2 combat h.2.2⟩

#print axioms initialized
#print axioms live_reference
#print axioms attacker_sublist
#print axioms blocker_sublist
#print axioms pruned
#print axioms reference_extended
#print axioms extended
#print axioms announces
end ActivatedCombatMembership
