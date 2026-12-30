import SpellResourcePost

open Aeneas Aeneas.Std mtg_engine
namespace SpellResourceInstruction
open SpellResource SpellResourcePost

def charge : spells.Instruction → Nat
  | .Modify _ change => (max change.power.val change.toughness.val).toNat
  | _ => 0

theorem registry_charge (card : cards.Card) (hc : card.val < 52) :
    ∀ program, (Mana.facts card).ability = .Spell program → charge program.first = credit card := by
  have all : ∀ i : Fin 52, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
      ∀ program, f.ability = .Spell program → charge program.first = credit (Usize.ofNat i.val (by scalar_tac)) := by
    intro i f hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst f <;> simp [charge,credit]
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

theorem positive_bounded (g : Game) (h : Nonnegative g) : SpellTemporaryBounds.Bounded 32767 g := by
  intro i p hp
  have mem : p ∈ objects g := by
    fin_cases i <;> simp only [objects,List.mem_append]
    · exact Or.inl hp
    · exact Or.inr hp
  have pos := h p mem
  simp only [SpellTemporaryBounds.Stats]
  exact ⟨pos.1,by scalar_tac,pos.2,by scalar_tac⟩

theorem bounded_positive (g : Game) (limit : Int) (h : SpellTemporaryBounds.Bounded limit g) :
    Nonnegative g := by
  intro p hp
  simp only [objects,List.mem_append] at hp
  rcases hp with hp | hp
  · exact ⟨(h 0 p hp).1,(h 0 p hp).2.2.1⟩
  · exact ⟨(h 1 p hp).1,(h 1 p hp).2.2.1⟩

theorem modify (g after : Game) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g after change id) (fresh : InteractionIdentity.Fresh g)
    (positive : Nonnegative g)
    (amount : 0 ≤ change.power.val ∧ change.power.val ≤ 4 ∧
      0 ≤ change.toughness.val ∧ change.toughness.val ≤ 4) :
    Growth g after (charge (.Modify .First change)) := by
  have pos := SpellTemporaryBounds.modify 32767 g after id change h (positive_bounded g positive) amount
  have pow := modified_power g after id change h fresh
  have tough := modified_toughness g after id change h fresh
  have pc : change.power.val ≤ (charge (.Modify .First change) : Int) := by
    simp only [charge]
    omega
  have tc : change.toughness.val ≤ (charge (.Modify .First change) : Int) := by
    simp only [charge]
    omega
  have cz : (0 : Int) ≤ charge (.Modify .First change) := by omega
  refine ⟨bounded_positive after _ pos,?_,?_,?_⟩
  · split_ifs at pow <;> omega
  · split_ifs at tough <;> omega
  · obtain ⟨b0,b1,h0,h1,rfl⟩ := h
    simp [graveCredit,SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq]

theorem destroy (g after : Game) (id : U8)
    (h : SpellDestroy.Destroyed g id after) (positive : Nonnegative g) : Growth g after 0 := by
  obtain ⟨gr0,gr1,b0,b1,h0,h1,rfl⟩ := h
  apply removed g _ positive
  · have s0 : (g.seats.val[0].board.val.filter (fun p => !(p.id == id))).Sublist g.seats.val[0].board.val := List.filter_sublist
    have s1 : (g.seats.val[1].board.val.filter (fun p => !(p.id == id))).Sublist g.seats.val[1].board.val := List.filter_sublist
    simpa [objects,SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.2,h1.2,
      SpellDestroy.retained] using s0.append s1
  · simp [graveCredit,SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.1,h1.1,credits]
    omega

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (first second failed : Bool)
    (h : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) first second failed after)
    (positive : Nonnegative g) : Growth g after 0 := by
  obtain ⟨s,hd,rfl⟩ := h
  have b := hd.2.2.2.2.2.1
  have gr := hd.2.2.2.2.1
  have obj : objects {g with seats := g.seats.set (OpeningTransition.actorIndex spell.controller) s} = objects g := by
    cases hc : spell.controller <;>
      simpa [objects,OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,hc] using
        congrArg alloc.vec.Vec.val b
  constructor
  · simpa only [Nonnegative,obj] using positive
  · simp [power,obj]
  · simp [toughness,obj]
  · cases hc : spell.controller <;>
      simp [graveCredit,OpeningTransition.actorIndex,Array.set_val_eq,hc,
        show s.graveyard = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard from gr,
        TwoDeck.atPlayer,TwoDeck.player]

theorem weaken (g after : Game) (a b : Nat) (h : Growth g after a) (le : a ≤ b) : Growth g after b :=
  ⟨h.nonnegative,by have := h.power; omega,by have := h.toughness; omega,h.grave⟩

theorem instruction (g after : Game) (spell : StackSpell) (instr : spells.Instruction)
    (first second failed : Bool) (supported : SpellRegistry.SupportedInstruction instr)
    (h : SpellInstruction.Effect g spell instr first second failed after)
    (fresh : InteractionIdentity.Fresh g) (positive : Nonnegative g) : Growth g after (charge instr) := by
  cases instr with
  | AddCounters _ _ | CreateTokens _ _ _ => contradiction
  | Damage source slot quantity => cases quantity; contradiction
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact draw g after spell amount first second failed h positive
  | Destroy slot =>
    cases slot <;> simp only [SpellRegistry.SupportedInstruction] at supported
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell .First first second with
    | none => simp only [ht] at h; rw [h.2]; exact unchanged g positive
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; exact unchanged g positive
      | Creature id => exact destroy g after id (by simpa only [ht] using h.2) positive
  | Modify slot change =>
    cases slot <;> simp only [SpellRegistry.SupportedInstruction] at supported
    simp only [SpellInstruction.Effect] at h
    cases ht : SpellInstruction.selected spell .First first second with
    | none => simp only [ht] at h; rw [h.2]; exact weaken g g 0 _ (unchanged g positive) (Nat.zero_le _)
    | some target =>
      cases target with
      | Player player => simp only [ht] at h; rw [h.2]; exact weaken g g 0 _ (unchanged g positive) (Nat.zero_le _)
      | Creature id => exact modify g after id change (by simpa only [ht] using h.2) fresh positive supported

#print axioms instruction
#print axioms registry_charge
end SpellResourceInstruction
