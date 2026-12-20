import ManaObservation

open Aeneas Aeneas.Std mtg_engine
namespace InteractionDecisionProjection

/-- The comparison label retains every spell/payment/target/pass constructor.
Only the identity of an interchangeable basic mana source is abstracted. The
actual menu and transported action retain that identity. -/
inductive Decision where
  | activate
  | exactAction (action : Action)

def decision : Action → Decision
  | .ActivateMana _ => .activate
  | action => .exactAction action

def decisions (actions : List Action) : List Decision := actions.map decision

/-- Every activation occurrence is retained, including the number of available
source choices. No activation is silently folded into a cast. -/
theorem mana_labels (pool : interaction.ManaPool) (board : List Permanent) :
    decisions (InteractionManaMenu.menu pool board) =
      List.replicate (InteractionManaMenu.menu pool board).length Decision.activate := by
  induction board with
  | nil => simp [InteractionManaMenu.menu,decisions]
  | cons p ps ih =>
    simp only [InteractionManaMenu.menu,List.flatMap_cons] at *
    by_cases available : InteractionManaMenu.available pool p
    · simpa [available,decisions,decision,List.replicate_succ] using congrArg (List.cons Decision.activate) ih
    · simpa [available,decisions] using ih

/-- An eligible source is an untapped land with room in its own pool coordinate. -/
theorem available_iff (pool : interaction.ManaPool) (p : Permanent) :
    InteractionManaMenu.available pool p ↔ Mana.available p = true ∧
      (InteractionMana.amounts pool)[(InteractionManaMenu.kind p.card).val]! < 65535 := by
  simp [InteractionManaMenu.available,Mana.available,Bool.and_eq_true,or_assoc,and_assoc]

theorem mana_count (pool : interaction.ManaPool) (board : List Permanent) (kind : Usize)
    (same : ∀ p ∈ board, Mana.available p = true → InteractionManaMenu.kind p.card = kind) :
    (InteractionManaMenu.menu pool board).length =
      if (InteractionMana.amounts pool)[kind.val]! < 65535 then ManaGame.ready board else 0 := by
  induction board with
  | nil => simp [InteractionManaMenu.menu,ManaGame.ready]
  | cons p ps ih =>
    have tail := ih (fun q hq => same q (by simp [hq]))
    simp only [InteractionManaMenu.menu,List.flatMap_cons,List.length_append] at *
    by_cases untapped : Mana.available p = true
    · have color := same p (by simp) untapped
      have available : InteractionManaMenu.available pool p ↔ (InteractionMana.amounts pool)[kind.val]! < 65535 := by
        rw [available_iff,untapped,color]
        simp
      by_cases room : (InteractionMana.amounts pool)[kind.val]! < 65535
      · have offered := available.mpr room
        rw [if_pos room] at tail ⊢
        simp [offered,ManaGame.ready,untapped] at tail ⊢
        omega
      · have excluded : ¬InteractionManaMenu.available pool p := fun offered => room (available.mp offered)
        rw [if_neg room] at tail ⊢
        simp [excluded] at tail ⊢
        exact tail
    · have excluded : ¬InteractionManaMenu.available pool p := fun offered => untapped ((available_iff pool p).mp offered).1
      simpa [excluded,ManaGame.ready,untapped] using tail

/-- Equal count projections provide a real corresponding legal action; this
is not an assertion that the two raw source-ID menus are identical. -/
theorem offered {left right : List Action} (same : decisions left = decisions right)
    {action : Action} (member : action ∈ left) :
    ∃ other ∈ right, decision action = decision other := by
  have mapped : decision action ∈ decisions right := same ▸ List.mem_map.mpr ⟨action,member,rfl⟩
  obtain ⟨other,member,equal⟩ := List.mem_map.mp mapped
  exact ⟨other,member,equal.symm⟩

end InteractionDecisionProjection
