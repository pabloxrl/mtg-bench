import SharedGlobalOpening
import SharedInterfaceMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedActionKinds

theorem attacks (g : Game) (action : Action) (member : action ∈ SharedAttackAPI.attackMenu g) :
    action = .FinishAttacks ∨ action = .Concede ∨ ∃ id, action = .Attack id := by
  rcases List.mem_append.mp member with attack | finish
  · obtain ⟨p,_,equal⟩ := List.mem_map.mp attack
    exact Or.inr (Or.inr ⟨p.id,equal.symm⟩)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at finish
    rcases finish with done | concede
    · exact Or.inl done
    · exact Or.inr (Or.inl concede)

theorem blocks (g : Game) (action : Action) (member : action ∈ SharedBlockAPI.blockMenu g) :
    action = .FinishBlocks ∨ action = .Concede ∨ ∃ blocker attacker, action = .Block blocker attacker := by
  rcases List.mem_append.mp member with block | finish
  · obtain ⟨p,_,choices⟩ := List.mem_flatMap.mp block
    unfold SharedBlockMenu.blockChoices at choices
    split at choices
    · simp at choices
    · split at choices
      · simp at choices
      · split at choices
        · simp at choices
        · obtain ⟨c,_,equal⟩ := List.mem_map.mp choices
          exact Or.inr (Or.inr ⟨p.id,c.attacker,equal.symm⟩)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at finish
    rcases finish with done | concede
    · exact Or.inl done
    · exact Or.inr (Or.inl concede)

theorem bottoms (n : Nat) (action : Action) (member : action ∈ OpeningActions.bottoms n ++ [.Concede]) :
    action = .Concede ∨ ∃ k, k < n ∧ action = .Bottom (OpeningActions.index k) := by
  rcases List.mem_append.mp member with bottom | concede
  · obtain ⟨k,range,equal⟩ := List.mem_map.mp bottom
    exact Or.inr ⟨k,List.mem_range.mp range,equal.symm⟩
  · exact Or.inl (List.mem_singleton.mp concede)

theorem discards (n : Nat) (action : Action) (member : action ∈ TurnMenus.discards n ++ [.Concede]) :
    action = .Concede ∨ ∃ k, k < n ∧ action = .Discard (OpeningActions.index k) := by
  rcases List.mem_append.mp member with discard | concede
  · obtain ⟨k,range,equal⟩ := List.mem_map.mp discard
    exact Or.inr ⟨k,List.mem_range.mp range,equal.symm⟩
  · exact Or.inl (List.mem_singleton.mp concede)

theorem damage (g : Game) (actions : List Action) (menu : SharedDamageMenu.Menu g actions)
    (action : Action) (member : action ∈ actions) :
    action = .Concede ∨ (∃ attacker, action = .AssignPlayer attacker) ∨ ∃ attacker blocker, action = .Assign attacker blocker := by
  rcases menu with ⟨_,rfl⟩ | ⟨i,c,_,_,rfl⟩
  · exact Or.inl (List.mem_singleton.mp member)
  · rcases List.mem_append.mp member with choices | concede
    · rcases List.mem_append.mp choices with face | blockers
      · split at face
        · exact Or.inr (Or.inl ⟨c.attacker,List.mem_singleton.mp face⟩)
        · simp at face
      · obtain ⟨b,_,equal⟩ := List.mem_map.mp blockers
        exact Or.inr (Or.inr ⟨c.attacker,b,equal.symm⟩)
    · exact Or.inl (List.mem_singleton.mp concede)

#print axioms attacks
#print axioms blocks
#print axioms bottoms
#print axioms discards
#print axioms damage
end SharedActionKinds
