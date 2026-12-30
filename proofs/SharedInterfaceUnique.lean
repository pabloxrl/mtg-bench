import SharedInterfaceMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedInterfaceUnique

theorem next_unique {g : Game} {i j : Option Usize}
    (hi : AdvancedPending.Next g i) (hj : AdvancedPending.Next g j) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      obtain ⟨_,c,hc,hp,_⟩ := hj
      have impossible := hi c (List.mem_of_getElem? hc)
      rw [hp] at impossible
      contradiction
  | some i =>
    cases j with
    | none =>
      obtain ⟨_,c,hc,hp,_⟩ := hi
      have impossible := hj c (List.mem_of_getElem? hc)
      rw [hp] at impossible
      contradiction
    | some j =>
      obtain ⟨_,c,hc,hp,hfirst⟩ := hi
      obtain ⟨_,d,hd,hq,hsecond⟩ := hj
      have he : i.val = j.val := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hl | hl
        · have impossible := hsecond i.val hl c hc
          rw [hp] at impossible
          contradiction
        · have impossible := hfirst j.val hl d hd
          rw [hq] at impossible
          contradiction
      exact congrArg some (by scalar_tac)

theorem damage_unique {g : Game} {a b : List Action}
    (ha : SharedDamageMenu.Menu g a) (hb : SharedDamageMenu.Menu g b) : a = b := by
  rcases ha with ⟨hn,rfl⟩ | ⟨i,c,hi,hc,rfl⟩
  · rcases hb with ⟨_,rfl⟩ | ⟨j,d,hj,hd,rfl⟩
    · rfl
    · have he := next_unique hn hj; contradiction
  · rcases hb with ⟨hn,rfl⟩ | ⟨j,d,hj,hd,rfl⟩
    · have he := next_unique hi hn; contradiction
    · have he := Option.some.inj (next_unique hi hj)
      subst j
      have hcd := Option.some.inj (hc.symm.trans hd)
      subst d
      rfl

theorem menu_unique {g : Game} {a b : List Action}
    (ha : SharedInterfaceMenu.Menu g a) (hb : SharedInterfaceMenu.Menu g b) : a = b := by
  by_cases ho : g.outcome.isSome = true
  · have ea : a = [] := by simpa [SharedInterfaceMenu.Menu,ho] using ha
    have eb : b = [] := by simpa [SharedInterfaceMenu.Menu,ho] using hb
    exact ea.trans eb.symm
  by_cases pending : TriggerOrder.owner g.triggers ≠ none
  · have ea : a = SharedTriggerOrdered.actions g g.actor := by simpa [SharedInterfaceMenu.Menu,ho,pending] using ha
    have eb : b = SharedTriggerOrdered.actions g g.actor := by simpa [SharedInterfaceMenu.Menu,ho,pending] using hb
    exact ea.trans eb.symm
  by_cases point : g.priority_point.isSome = true
  · have ea : a = SharedLegalMenu.menu g := by simpa [SharedInterfaceMenu.Menu,ho,pending,point] using ha
    have eb : b = SharedLegalMenu.menu g := by simpa [SharedInterfaceMenu.Menu,ho,pending,point] using hb
    exact ea.trans eb.symm
  cases hp : g.phase <;> simp [SharedInterfaceMenu.Menu,ho,pending,point,hp] at ha hb
  all_goals first | exact ha.trans hb.symm | exact damage_unique ha hb


#print axioms menu_unique
end SharedInterfaceUnique
