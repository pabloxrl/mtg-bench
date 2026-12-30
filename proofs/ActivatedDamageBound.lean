import ActivatedTemporary

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageBound

/-- After lethal removal, a surviving creature's marked damage is below its
    bounded toughness. Lands retain the separately preserved zero-damage rule. -/
theorem survivor_room (board : List Permanent) (dt : Array Bool 240#usize)
    (cards : ∀ p ∈ board, p.card.val < 52)
    (temporary : ∀ p ∈ board, SpellTemporaryBounds.Stats 320 p)
    (lands : ∀ p ∈ board, SpellTargets.permanentLand p = true → p.damage.val = 0)
    (counters : ∀ p ∈ board, p.plus_one_counters.val ≤ 0)
    (p : Permanent) (member : p ∈ SpellStateBased.survivors dt board) :
    p.damage.val ≤ 327 := by
  obtain ⟨present,alive⟩ := List.mem_filter.mp member
  have base := SpellRegistry.base_toughness p.card (cards p present)
  have stats := temporary p present
  have counter := counters p present
  have printed : (PermanentToughness.printed p).val ≤ 7 := by
    cases ht : p.token <;> simp [PermanentToughness.printed,ht] <;> omega
  have classification := (SpellTargets.land_refines p.card (cards p present)).symm.trans
    (Mana.catalog_land_refines p.card (cards p present))
  have flag : SpellTargets.permanentLand p =
      (p.token.isNone && (p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37)) := by
    simp only [Result.ok.injEq] at classification
    apply Bool.eq_iff_iff.mpr
    simp [SpellTargets.permanentLand,classification,or_assoc]
  by_cases land : SpellTargets.permanentLand p = true
  · rw [lands p present land]
    decide
  · have notLand : SpellTargets.permanentLand p = false := Bool.eq_false_iff.mpr land
    rw [flag] at notLand
    simp [AdvancedDeaths.dead, notLand] at alive
    simp only [SpellTemporaryBounds.Stats] at stats
    have bound := alive.1
    unfold PermanentToughness.effective at bound
    omega

def LandsZero (g : Game) : Prop :=
  ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val,
    SpellTargets.permanentLand p = true → p.damage.val = 0

def Room (g : Game) : Prop :=
  ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.damage.val ≤ 327

theorem margin (g : Game) (h : Room g) (amount : Nat) (small : amount ≤ 65208) :
    ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.damage.val + amount ≤ 65535 := by
  intro i p hp
  have bound := h i p hp
  omega

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => LandsZero g ∧ Room g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  have boards : ∀ i : Fin 2, g.seats.val[i.val].board.val = [] := by
    intro i
    exact (h.seats i).board
  constructor
  · intro i p hp; rw [boards i] at hp; contradiction
  · intro i p hp; rw [boards i] at hp; contradiction

theorem legal_nonland (g : Game) (fresh : InteractionIdentity.Fresh g) (id : U8)
    (legal : SpellTargets.legal g .AnyTarget (.Creature id) = true)
    (p : Permanent) (member : p ∈ g.seats[0].board.val ++ g.seats[1].board.val)
    (same : p.id = id) : SpellTargets.permanentLand p = false := by
  have found : (g.seats[0].board.val ++ g.seats[1].board.val).find? (fun p => p.id == id) =
      SpellTargets.found g id := by simp [SpellTargets.found,List.find?_append]
  cases hf : SpellTargets.found g id with
  | none => simp [SpellTargets.legal,hf] at legal
  | some q =>
    have search := found.trans hf
    have present := List.mem_of_find?_eq_some search
    have matched : q.id = id := by simpa using List.find?_some search
    have nodup : ((g.seats[0].board.val ++ g.seats[1].board.val).map (fun p => p.id.val)).Nodup := by
      simpa only [List.map_append,InteractionIdentity.ids] using fresh.unique
    have eq : q = p := List.inj_on_of_nodup_map nodup present member
      (congrArg UScalar.val (matched.trans same.symm))
    simp [SpellTargets.legal,hf,SpellTargets.allowed,eq] at legal
    exact legal.1

theorem damage_seat (s r : Seat) (id : U8) (amount : U16)
    (h : InteractionCreatureTargets.SeatEffect s r id amount)
    (lands : ∀ p ∈ s.board.val, SpellTargets.permanentLand p = true → p.damage.val = 0)
    (nonland : ∀ p ∈ s.board.val, p.id = id → SpellTargets.permanentLand p = false) :
    ∀ p ∈ r.board.val, SpellTargets.permanentLand p = true → p.damage.val = 0 := by
  intro p hp land
  have mapped : TwoDeck.permanent p ∈ r.board.val.map TwoDeck.permanent := List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [h.2.2.2.2] at mapped
  obtain ⟨old,present,eq⟩ := List.mem_map.mp mapped
  have card := congrArg TwoDeck.Permanent.card eq
  have damage := congrArg TwoDeck.Permanent.damage eq
  have token := congrArg TwoDeck.Permanent.token eq
  simp only [InteractionCreatureDamage.marked,TwoDeck.permanent] at card damage token
  have cards : old.card = p.card := UScalar.eq_of_val_eq card
  have oldland : SpellTargets.permanentLand old = true := by simpa [SpellTargets.permanentLand,cards,token] using land
  have different : old.id ≠ id := by
    intro same
    have impossible := nonland old present same
    rw [oldland] at impossible
    contradiction
  have zero := lands old present oldland
  simp [different,zero] at damage
  omega

theorem damage (g after : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount after)
    (fresh : InteractionIdentity.Fresh g) (lands : LandsZero g) : LandsZero after := by
  cases target with
  | Player player =>
    obtain ⟨life,hl,rfl⟩ := effect
    intro i
    fin_cases i <;> cases player <;> simp [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
    all_goals first | exact lands 0 | exact lands 1
  | Creature id =>
    simp only [SpellDamage.Effect] at effect
    split_ifs at effect with legal
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect
      have b0 := damage_seat _ _ _ _ h0 (lands 0)
        (fun p hp same => legal_nonland g fresh id legal p (List.mem_append_left _ hp) same)
      have b1 := damage_seat _ _ _ _ h1 (lands 1)
        (fun p hp same => legal_nonland g fresh id legal p (List.mem_append_right _ hp) same)
      intro i
      fin_cases i <;> simp [Array.set_val_eq]
      · exact b0
      · exact b1
    · subst after; exact lands

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (h : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed after)
    (lands : LandsZero g) : LandsZero after := by
  obtain ⟨s,hd,rfl⟩ := h
  intro i
  have b0 := lands 0
  have b1 := lands 1
  simp at b0 b1
  fin_cases i <;> cases hc : spell.controller <;>
    simp [hd.2.2.2.2.2.1,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc,b0,b1]
  all_goals assumption

theorem selected_lands (g after : Game) (spell : StackSpell)
    (program : spells.Program) (first second failed : Bool)
    (selected : ActivatedRegistry.SelectedProgram program)
    (executed : SpellProgram.Executed g after spell program first second failed)
    (fresh : InteractionIdentity.Fresh g) (lands : LandsZero g) : LandsZero after := by
  unfold SpellProgram.Executed at executed
  split_ifs at executed
  · obtain ⟨middle,failedHead,head,tail⟩ := executed
    simp only [selected.1] at tail
    rw [tail.1]
    rcases selected.2 with damage | draw
    · rw [damage.2] at head
      change failedHead = false ∧ _ at head
      have effect := head.2
      cases choice : SpellInstruction.selected spell .First first second with
      | none =>
        simp only [choice] at effect
        rw [effect]; exact lands
      | some target =>
        simp only [choice] at effect
        exact ActivatedDamageBound.damage g middle target 1#u16 effect fresh lands
    · rw [draw.2] at head
      exact ActivatedDamageBound.draw g middle spell 1#u16 failedHead head lands
  · rw [executed.1]; exact lands

theorem post_lands (g pruned : Game) (h : ActivatedPost.Post g pruned)
    (lands : LandsZero g) : LandsZero pruned := by
  obtain ⟨s0,s1,h0,h1,hframe,hcombat⟩ := h
  have kept0 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    g.seats.val[0].board.val
  have kept1 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    g.seats.val[1].board.val
  rw [← h0.2.2.2.2] at kept0
  rw [← h1.2.2.2.2] at kept1
  rw [hframe]
  intro i
  fin_cases i <;> simp [ActivatedPost.cleared,Array.set_val_eq]
  · intro p hp; exact lands 0 p (kept0.subset hp)
  · intro p hp; exact lands 1 p (kept1.subset hp)

theorem post (g pruned : Game) (h : ActivatedPost.Post g pruned)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (temporary : SpellTemporaryBounds.Bounded 320 g) (lands : LandsZero g)
    (counters : SpellCounterBound.Bounded 0 g) : Room pruned := by
  obtain ⟨s0,s1,h0,h1,hframe,hcombat⟩ := h
  have b0 := survivor_room g.seats.val[0].board.val (Array.repeat 240#usize false)
    (cards 0) (temporary 0) (lands 0) (counters 0)
  have b1 := survivor_room g.seats.val[1].board.val (Array.repeat 240#usize false)
    (cards 1) (temporary 1) (lands 1) (counters 1)
  rw [← h0.2.2.2.2] at b0
  rw [← h1.2.2.2.2] at b1
  rw [hframe]
  intro i
  fin_cases i <;> simp [ActivatedPost.cleared,Array.set_val_eq]
  · exact b0
  · exact b1

@[step] theorem resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (selected : ActivatedRegistry.SelectedProgram program)
    (domain : ActivatedPost.Composition g spell program)
    (fresh : InteractionIdentity.Fresh g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (temporary : SpellTemporaryBounds.Bounded 320 g) (lands : LandsZero g)
    (counters : SpellCounterBound.Bounded 0 g) :
    Game.resolve_spell g spell ⦃ r => LandsZero r ∧ Room r ⦄ := by
  rw [ActivatedResolution.dispatch g spell source program payload]
  apply WP.spec_mono (ActivatedPost.resolve g spell program source payload
    domain.targets domain.head domain.next domain.post)
  intro r h
  obtain ⟨after,failed,pruned,executed,cleaned,state⟩ := h
  have afterLands := selected_lands g after spell program _ _ failed selected executed fresh lands
  have afterTemp := ActivatedDomain.selected_temporary 320 g after spell program _ _ failed selected executed temporary
  have afterCards : ∀ i : Fin 2, ∀ p ∈ after.seats.val[i.val].board.val, p.card.val < 52 := by
    have objects := SpellObjects.executed g after spell program _ _ failed (ActivatedRegistry.no_allocation program selected) executed
    intro i p hp
    have mem := (objects i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩)
    obtain ⟨old,hold,key⟩ := List.mem_map.mp mem
    have same := congrArg Prod.snd key
    have hc := cards i old hold
    simp only [SpellObjects.key] at same
    omega
  have prunedLands := post_lands after pruned cleaned afterLands
  have afterCounters := SpellCounterBound.preserved 0 g after spell program _ _ failed
    (ActivatedRegistry.no_counters program selected) counters executed
  have prunedRoom := post after pruned cleaned afterCards afterTemp afterLands afterCounters
  rw [state]
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨prunedLands,prunedRoom⟩

#print axioms margin
#print axioms initialized
#print axioms resolves
#print axioms selected_lands
#print axioms post_lands
#print axioms legal_nonland
#print axioms damage
#print axioms post
#print axioms survivor_room
end ActivatedDamageBound
