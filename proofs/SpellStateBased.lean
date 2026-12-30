import SpellTargets
import AdvancedDeaths

open Aeneas Aeneas.Std mtg_engine
namespace SpellStateBased
noncomputable section

/-- Spell and combat cleanup execute the same extracted removal operation. -/
abbrev dead := AdvancedDeaths.dead
abbrev survivors := AdvancedDeaths.survivors
abbrev deaths := AdvancedDeaths.deaths

alias filter_take_succ := AdvancedDeaths.filter_take_succ
alias survivors_succ := AdvancedDeaths.survivors_succ
alias deaths_succ := AdvancedDeaths.deaths_succ
alias survivors_length := AdvancedDeaths.survivors_length
alias deaths_length := AdvancedDeaths.deaths_length
alias partition := AdvancedDeaths.partition
alias survivor_origin := AdvancedDeaths.survivor_origin
theorem survivors_sublist (dt : Array Bool 240#usize) (ps : List Permanent) :
    (survivors dt ps).Sublist ps := AdvancedDeaths.survivors_sublist dt ps

@[step] theorem remove_loop (s : Seat) (dt : Array Bool 240#usize)
    (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52)
    (hids : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val, PermanentToughness.Bounds p) :
    Seat.remove_lethal_loop s dt (alloc.vec.Vec.new Permanent) 0#usize ⦃ r =>
      r.1 = s.life ∧ r.2.1 = s.hand ∧ r.2.2.1 = s.library ∧
      r.2.2.2.1.val = s.graveyard.val ++ deaths dt s.board.val ∧
      r.2.2.2.2.val = survivors dt s.board.val ⦄ :=
  AdvancedDeaths.remove_loop s dt hb hg hc hids ht

@[step] theorem remove_checked (s : Seat) (dt : Array Bool 240#usize)
    (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52)
    (hids : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val, PermanentToughness.Bounds p) :
    Seat.remove_lethal s dt ⦃ r => r.life = s.life ∧ r.hand = s.hand ∧ r.library = s.library ∧
      r.graveyard.val = s.graveyard.val ++ deaths dt s.board.val ∧
      r.board.val = survivors dt s.board.val ⦄ :=
  AdvancedDeaths.remove_checked s dt hb hg hc hids ht

#print axioms remove_loop
#print axioms remove_checked
end
end SpellStateBased
