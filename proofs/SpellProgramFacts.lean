import AdvancedPrunedEntries
import SpellResourceResolution

open Aeneas Aeneas.Std mtg_engine
namespace SpellProgramFacts
open AdvancedPrunedEntries

/-- The selected changes grant only flying. Haste and vigilance would affect
    declarations already on the stack and require a wider composition theorem. -/
def Selected : spells.Instruction → Prop
  | .Draw .Controller (.Fixed _) => True
  | .Destroy .First => True
  | .Modify .First change => change.grant.vigilance = false ∧ change.grant.haste = false
  | _ => False

theorem selected (card : cards.Card) (hc : card.val < 52) (program : spells.Program)
    (ability : (Mana.facts card).ability = .Spell program) :
    program.second = none ∧ Selected program.first := by
  have all : ∀ i : Fin 52, ∀ program,
      (cards.CATALOG.val[i.val]!).ability = .Spell program →
        program.second = none ∧ Selected program.first := by
    intro i p
    fin_cases i <;> simp [cards.CATALOG]
    all_goals intro he; subst p; simp [Selected,keywords.Keywords.NONE]
  exact all ⟨card.val,hc⟩ program ability

def Origin (p q : Permanent) : Prop := DeclarationAttributes p q ∧ p.damage = q.damage

theorem Origin.refl (p : Permanent) : Origin p p := ⟨DeclarationAttributes.refl p,rfl⟩

structure Facts (g r : Game) (controller : Player) (failed : Bool) : Prop where
  frame : SpellConservation.Frame g r
  life : ∀ i : Fin 2, r.seats.val[i.val].life = g.seats.val[i.val].life
  library : ∀ i : Fin 2, r.seats.val[i.val].library.length ≤ g.seats.val[i.val].library.length
  empty : failed = true → (TwoDeck.atPlayer r.seats (TwoDeck.player controller)).library.val = []
  origins : ∀ i : Fin 2, ∀ q ∈ r.seats.val[i.val].board.val,
    ∃ p ∈ g.seats.val[i.val].board.val, Origin p q

theorem unchanged (g : Game) (controller : Player) : Facts g g controller false :=
  ⟨by cases g; rfl,fun _ => rfl,fun _ => le_rfl,by simp,
    fun _ p hp => ⟨p,hp,Origin.refl p⟩⟩

theorem modified_board {before after : alloc.vec.Vec Permanent} {change : spells.Modification} {id : U8}
    (h : SpellModify.BoardResult before after change id)
    (vig : change.grant.vigilance = false) (haste : change.grant.haste = false) :
    ∀ q ∈ after.val, ∃ p ∈ before.val, Origin p q := by
  intro q hq
  have hm : TwoDeck.permanent q ∈ after.val.map TwoDeck.permanent := List.mem_map.mpr ⟨q,hq,rfl⟩
  rw [h] at hm
  obtain ⟨p,hp,same⟩ := List.mem_map.mp hm
  refine ⟨p,hp,?_⟩
  split at same
  all_goals
    have hi := congrArg TwoDeck.Permanent.id same
    have hc := congrArg TwoDeck.Permanent.card same
    have ht := congrArg TwoDeck.Permanent.tapped same
    have hs := congrArg TwoDeck.Permanent.sick same
    have hd := congrArg TwoDeck.Permanent.damage same
    have hv := congrArg (fun p : TwoDeck.Permanent => p.temporaryGrants.vigilance) same
    have hh := congrArg (fun p : TwoDeck.Permanent => p.temporaryGrants.haste) same
    simp only [SpellModify.changed,TwoDeck.permanent,SpellCharacteristics.grants,vig,haste,Bool.or_false] at hi hc ht hs hd hv hh
    exact ⟨⟨by scalar_tac,by scalar_tac,ht,hs,hv,hh⟩,by scalar_tac⟩

theorem draw (g r : Game) (controller : Player) (amount : U16) (failed : Bool)
    (h : ∃ s : Seat, SpellDraw.DrawState (TwoDeck.atPlayer g.seats (TwoDeck.player controller)) s failed amount.val ∧
      r = {g with seats := g.seats.set (OpeningTransition.actorIndex controller) s}) : Facts g r controller failed := by
  obtain ⟨s,hs,rfl⟩ := h
  have life := hs.2.2.2.1
  have board := hs.2.2.2.2.2.1
  have length := hs.1
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> cases a : controller <;>
      simp [OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,a,life]
  · intro i
    fin_cases i <;> cases a : controller <;>
      simp [OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,a,length]
  · intro failed'
    have bound : (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).library.length < amount.val := by
      simpa only [hs.2.2.1,decide_eq_true_eq] using failed'
    have empty : s.library.val = [] := List.length_eq_zero_iff.mp (by change s.library.length = 0; omega)
    cases a : controller <;>
      simp [OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,a,empty]
  · intro i q hq
    fin_cases i <;> cases a : controller
    all_goals
      simp [OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,a,board] at hq
      exact ⟨q,hq,Origin.refl q⟩

theorem destroy (g r : Game) (controller : Player) (id : U8)
    (h : SpellDestroy.Destroyed g id r) : Facts g r controller false := by
  obtain ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩ := h
  have sub0 : board0.val.Sublist g.seats.val[0].board.val := by rw [h0.2]; exact List.filter_sublist
  have sub1 : board1.val.Sublist g.seats.val[1].board.val := by rw [h1.2]; exact List.filter_sublist
  refine ⟨rfl,?_,?_,by simp,?_⟩
  · intro i; fin_cases i <;> simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq]
  · intro i; fin_cases i <;> simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq]
  · intro i q hq
    fin_cases i <;> simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq] at hq ⊢
    · exact ⟨q,sub0.subset hq,Origin.refl q⟩
    · exact ⟨q,sub1.subset hq,Origin.refl q⟩

theorem modify (g r : Game) (controller : Player) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g r change id)
    (vig : change.grant.vigilance = false) (haste : change.grant.haste = false) : Facts g r controller false := by
  obtain ⟨board0,board1,h0,h1,rfl⟩ := h
  refine ⟨rfl,?_,?_,by simp,?_⟩
  · intro i; fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq]
  · intro i; fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq]
  · intro i q hq
    fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq] at hq ⊢
    · exact modified_board h0 vig haste q hq
    · exact modified_board h1 vig haste q hq

theorem instruction (g r : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool) (supported : Selected instruction)
    (h : SpellInstruction.Effect g spell instruction first second failed r) : Facts g r spell.controller failed := by
  cases instruction with
  | AddCounters slot quantity => cases supported
  | CreateTokens binding definition quantity => cases supported
  | Damage source slot quantity => cases quantity; contradiction
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact draw g r spell.controller amount failed h
  | Destroy slot =>
    cases slot <;> simp only [Selected] at supported
    simp only [SpellInstruction.Effect] at h
    obtain ⟨rfl,effect⟩ := h
    cases chosen : SpellInstruction.selected spell .First first second with
    | none => simp only [chosen] at effect; subst r; exact unchanged g spell.controller
    | some target =>
      cases target with
      | Player player => simp only [chosen] at effect; subst r; exact unchanged g spell.controller
      | Creature id => exact destroy g r spell.controller id (by simpa only [chosen] using effect)
  | Modify slot change =>
    cases slot <;> simp only [Selected] at supported
    simp only [SpellInstruction.Effect] at h
    obtain ⟨rfl,effect⟩ := h
    cases chosen : SpellInstruction.selected spell .First first second with
    | none => simp only [chosen] at effect; subst r; exact unchanged g spell.controller
    | some target =>
      cases target with
      | Player player => simp only [chosen] at effect; subst r; exact unchanged g spell.controller
      | Creature id =>
        exact modify g r spell.controller id change
          (by simpa only [chosen] using effect) supported.1 supported.2

theorem executed (g r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (hc : spell.card.val < 52)
    (ability : (Mana.facts spell.card).ability = .Spell program)
    (h : SpellProgram.Executed g r spell program first second failed) : Facts g r spell.controller failed := by
  have selected := selected spell.card hc program ability
  unfold SpellProgram.Executed at h
  split at h
  · obtain ⟨middle,failedHead,head,tail⟩ := h
    simp only [selected.1] at tail
    rw [tail.1,tail.2]
    exact instruction g middle spell program.first first second failedHead selected.2 head
  · rw [h.1,h.2]
    exact unchanged g spell.controller

#print axioms executed
end SpellProgramFacts
