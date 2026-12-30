import ActivatedPotentialFrame
import ActivatedFrames
import ActivatedRegistry

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPotentialResolution
open ActivatedPotential

def Credits (g after : Game) : Prop :=
  ∀ i : Fin 2, (after.seats.val[i.val].board.val.map (fun p => credit p.tapped)).sum ≤
    (g.seats.val[i.val].board.val.map (fun p => credit p.tapped)).sum

theorem damage_seat (s r : Seat) (id : U8) (amount : U16)
    (h : InteractionCreatureTargets.SeatEffect s r id amount) :
    (r.board.val.map (fun p => credit p.tapped)).sum = (s.board.val.map (fun p => credit p.tapped)).sum := by
  have mapped := congrArg (List.map (fun p : TwoDeck.Permanent => credit p.tapped)) h.2.2.2.2
  have equal : r.board.val.map (fun p => credit p.tapped) = s.board.val.map (fun p => credit p.tapped) := by
    simpa [List.map_map,Function.comp_def,InteractionCreatureDamage.marked,TwoDeck.permanent] using mapped
  rw [equal]

theorem damage (g after : Game) (target : Target) (amount : U16)
    (h : SpellDamage.Effect g target amount after) : Credits g after := by
  cases target with
  | Player player =>
    obtain ⟨life,hl,rfl⟩ := h
    intro i
    fin_cases i <;> cases player <;> simp [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
  | Creature id =>
    simp only [SpellDamage.Effect] at h
    split_ifs at h with legal
    · obtain ⟨s0,s1,rfl,h0,h1⟩ := h
      have b0 := damage_seat _ _ _ _ h0
      have b1 := damage_seat _ _ _ _ h1
      intro i
      fin_cases i <;> simp [Array.set_val_eq,b0,b1]
    · subst after; intro i; rfl

theorem draw (g after : Game) (spell : StackSpell) (amount : U16) (failed : Bool)
    (h : SpellInstruction.Effect g spell (.Draw .Controller (.Fixed amount)) false false failed after) :
    Credits g after := by
  obtain ⟨s,hd,rfl⟩ := h
  intro i
  fin_cases i <;> cases hc : spell.controller <;>
    simp [hd.2.2.2.2.2.1,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hc]

theorem executed (g after : Game) (spell : StackSpell)
    (program : spells.Program) (first second failed : Bool)
    (selected : ActivatedRegistry.SelectedProgram program)
    (execution : SpellProgram.Executed g after spell program first second failed) : Credits g after := by
  unfold SpellProgram.Executed at execution
  split_ifs at execution
  · obtain ⟨middle,failedHead,head,tail⟩ := execution
    simp only [selected.1] at tail
    rw [tail.1]
    rcases selected.2 with damage | draw
    · rw [damage.2] at head
      change failedHead = false ∧ _ at head
      have effect := head.2
      cases choice : SpellInstruction.selected spell .First first second with
      | none =>
        simp only [choice] at effect
        rw [effect]; intro i; rfl
      | some target =>
        simp only [choice] at effect
        exact ActivatedPotentialResolution.damage g middle target 1#u16 effect
    · rw [draw.2] at head
      exact ActivatedPotentialResolution.draw g middle spell 1#u16 failedHead head
  · rw [execution.1]; intro i; rfl

theorem post (g pruned : Game) (h : ActivatedPost.Post g pruned) : Credits g pruned := by
  obtain ⟨s0,s1,h0,h1,hframe,hcombat⟩ := h
  have kept0 := (SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    g.seats.val[0].board.val).map (fun p => credit p.tapped)
  have kept1 := (SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    g.seats.val[1].board.val).map (fun p => credit p.tapped)
  rw [← h0.2.2.2.2] at kept0
  rw [← h1.2.2.2.2] at kept1
  rw [hframe]
  intro i
  fin_cases i <;> simp [ActivatedPost.cleared,Array.set_val_eq]
  · exact List.Sublist.sum_le_sum kept0 (fun a _ => Nat.zero_le a)
  · exact List.Sublist.sum_le_sum kept1 (fun a _ => Nat.zero_le a)

theorem decreases (g r : Game) (remaining : SpellAllocation.Retained g r)
    (credits : Credits g r) (stacked : r.stack = g.stack) (mana : r.mana = g.mana) :
    potential r ≤ potential g := by
  have rem0 := remaining 0
  have rem1 := remaining 1
  have credit0 := credits 0
  have credit1 := credits 1
  simp only [SpellAllocation.remaining] at rem0 rem1
  change r.seats.val[0].hand.length + r.seats.val[0].library.length =
    g.seats.val[0].hand.length + g.seats.val[0].library.length at rem0
  change r.seats.val[1].hand.length + r.seats.val[1].library.length =
    g.seats.val[1].hand.length + g.seats.val[1].library.length at rem1
  change (r.seats.val[0].board.val.map (fun p => credit p.tapped)).sum ≤
    (g.seats.val[0].board.val.map (fun p => credit p.tapped)).sum at credit0
  change (r.seats.val[1].board.val.map (fun p => credit p.tapped)).sum ≤
    (g.seats.val[1].board.val.map (fun p => credit p.tapped)).sum at credit1
  simp only [potential,unspent,stacked,mana]
  omega

@[step] theorem resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (selected : ActivatedRegistry.SelectedProgram program)
    (domain : ActivatedPost.Composition g spell program) (budget : Budget g) :
    Game.resolve_spell g spell ⦃ r => Budget r ⦄ := by
  rw [ActivatedResolution.dispatch g spell source program payload]
  apply WP.spec_mono (ActivatedPost.resolve g spell program source payload
    domain.targets domain.head domain.next domain.post)
  intro r h
  obtain ⟨after,failed,pruned,execution,cleaned,state⟩ := h
  have one := executed g after spell program _ _ failed selected execution
  have two := post after pruned cleaned
  have frame := ActivatedFrames.resolution_frame g after pruned r spell program _ _ failed (ActivatedRegistry.no_allocation program selected) execution cleaned state
  have credits : Credits g r := by
    rw [state]
    intro i
    have bound := le_trans (two i) (one i)
    simp only [SpellProgram.finish]
    split_ifs <;> exact bound
  have mana : r.mana = g.mana := by
    have afterFrame := (SpellConservation.executed g after spell program _ _ failed execution).1
    obtain ⟨s0,s1,_,_,prunedFrame,_⟩ := cleaned
    rw [state]
    have same : pruned.mana = g.mana := by rw [prunedFrame]; change after.mana = g.mana; rw [afterFrame]
    simp only [SpellProgram.finish]
    split_ifs <;> exact same
  exact le_trans (decreases g r frame.1 credits frame.2.2 mana) budget

#print axioms resolves
#print axioms executed
#print axioms post
end ActivatedPotentialResolution
