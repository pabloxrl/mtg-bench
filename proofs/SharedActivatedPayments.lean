import ActivatedZeroCost
import ActivatedRegistry
import ActivatedSource
import SharedActivatedMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivatedPayments
open ActivatedMenu

def targetChoices (effect : activated.Effect) : spells.TargetChoices :=
  match effect with
  | .Mana _ _ => .None
  | .Program program => program.targets

noncomputable def actionsFor (g : Game) (source : Permanent) (ability : activated.Ability)
    (prepared : interaction.ManaPool → Option activated.Paid) (selections : List Targets)
    (payment : interaction.ManaPool) : List Action :=
  if (prepared payment).isSome then choices source.id payment (accepted g ability.effect) selections else []

theorem actions_bound (g : Game) (source : Permanent) (ability : activated.Ability)
    (prepared : interaction.ManaPool → Option activated.Paid) (selections : List Targets)
    (payment : interaction.ManaPool) :
    (actionsFor g source ability prepared selections payment).length ≤ selections.length := by
  unfold actionsFor
  split
  · simp only [choices,List.length_map]
    exact List.length_filter_le _ _
  · simp

theorem total_bound (g : Game) (source : Permanent) (ability : activated.Ability)
    (prepared : interaction.ManaPool → Option activated.Paid) (selections : List Targets)
    (payments : List interaction.ManaPool) :
    (payments.flatMap (actionsFor g source ability prepared selections)).length ≤ payments.length * selections.length := by
  induction payments with
  | nil => simp
  | cons payment rest ih =>
    have hb := actions_bound g source ability prepared selections payment
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def paymentLoop (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action) (index : Usize) :=
  activated.Game.add_activation_actions_loop0_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
    actions pool targets source
    ability.cost.tap ability.cost.mana ability.timing ability.effect payments index

@[step] theorem payments_refine (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action)
    (snapshot : activated.Source) (prepared : interaction.ManaPool → Option activated.Paid)
    (selections : alloc.vec.Vec Targets)
    (hs : Permanent.activation_source source = .ok snapshot)
    (prepare : ∀ p ∈ payments.val, activated.Ability.prepare ability snapshot pool p ⦃ r => r = prepared p ⦄)
    (select : activated.target_selections (targetChoices ability.effect) (alloc.vec.Vec.deref targets) ⦃ r => r = selections ⦄)
    (ready : SharedTargets.Ready g)
    (capacity : actions.length + payments.length * selections.length + payments.length + selections.length < Usize.max) :
    paymentLoop g source ability pool targets payments actions 0#usize ⦃ r =>
      r.val = actions.val ++ payments.val.flatMap (actionsFor g source ability prepared selections.val) ⦄ := by
  unfold paymentLoop activated.Game.add_activation_actions_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => payments.length - x.2.2.val)
    (fun x => x.2.1 = source ∧ x.2.2.val ≤ payments.length ∧
      x.1.val = actions.val ++ (payments.val.take x.2.2.val).flatMap (actionsFor g source ability prepared selections.val))
  · rintro ⟨cur,actual,j⟩ ⟨same,hj,he⟩
    dsimp only at same
    subst actual
    dsimp only at hj he
    have bound : cur.length ≤ actions.length + j.val * selections.length := by
      change cur.val.length ≤ actions.val.length + j.val * selections.val.length
      rw [he,List.length_append]
      have hb := total_bound g source ability prepared selections.val (payments.val.take j.val)
      have ht := List.length_take_le j.val payments.val
      have hm := Nat.mul_le_mul_right selections.val.length ht
      omega
    unfold activated.Game.add_activation_actions_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len payments
    · have hidx : j.val < payments.val.length := by scalar_tac
      simp only [hlt,↓reduceIte]
      change (do let s ← Permanent.activation_source source; _) ⦃ r => _ ⦄
      rw [hs]
      simp only [bind_ok]
      step as ⟨payment,hpayment⟩
      have member : payment ∈ payments.val := by rw [hpayment]; exact List.getElem_mem _
      step with prepare payment member as ⟨paid,hpaid⟩
      rw [hpaid]
      have advance : (payments.val.take (j.val+1)).flatMap (actionsFor g source ability prepared selections.val) =
          (payments.val.take j.val).flatMap (actionsFor g source ability prepared selections.val) ++
          actionsFor g source ability prepared selections.val payment := by
        rw [List.take_add_one,List.getElem?_eq_getElem hidx,← hpayment]
        simp only [Option.toList_some,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      cases hp : prepared payment with
      | none =>
        simp only [hp,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte,bind_ok]
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hn,advance]
        simpa [actionsFor,hp] using he
      | some paid =>
        have paidAt : prepared payments.val[j.val] = some paid := by simpa only [hpayment] using hp
        simp only [hp,core.option.Option.is_some,Option.isSome_some,↓reduceIte,bind_ok]
        cases effect : ability.effect <;> simp only [bind_ok]
        all_goals
          have selection := select
          simp only [targetChoices,effect] at selection
          step with selection as ⟨selected,hselected⟩
          subst selected
          have checked := SharedActivatedMenu.append_checked g source ability.effect payments j selections cur hidx
            (by have hm := Nat.mul_le_mul_right selections.length hj; scalar_tac) ready
          simp only [appendLoop,effect] at checked
          step with checked as ⟨added,returned,hadded,sourceEq⟩
          rw [sourceEq]
          step as ⟨next,hn⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hn,advance]
          simpa [actionsFor,hp,paidAt,he,hpayment,List.append_assoc,effect] using hadded
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have done : j.val = payments.length := by scalar_tac
      simpa [done] using he
  · simp

def sorceryPaymentLoop (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action) (index : Usize) :=
  activated.Game.add_activation_actions_loop0_loop1 g.seats g.active g.actor g.turn g.phase g.rng g.next_id g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
    actions pool targets source
    ability.cost.tap ability.cost.mana ability.timing ability.effect payments index

/-- The timing-restricted branch uses the identical checked payment semantics. -/
theorem sorcery_same (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action) (index : Usize) :
    sorceryPaymentLoop g source ability pool targets payments actions index =
      paymentLoop g source ability pool targets payments actions index := by rfl

@[step] theorem registered_payments (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action)
    (registered : source.card.val < 52) (prepared : interaction.ManaPool → Option activated.Paid)
    (selections : alloc.vec.Vec Targets)
    (prepare : ∀ p ∈ payments.val, activated.Ability.prepare ability (ActivatedSource.snapshot source) pool p ⦃ r => r = prepared p ⦄)
    (select : activated.target_selections (targetChoices ability.effect) (alloc.vec.Vec.deref targets) ⦃ r => r = selections ⦄)
    (ready : SharedTargets.Ready g)
    (capacity : actions.length + payments.length * selections.length + payments.length + selections.length < Usize.max) :
    paymentLoop g source ability pool targets payments actions 0#usize ⦃ r =>
      r.val = actions.val ++ payments.val.flatMap (actionsFor g source ability prepared selections.val) ⦄ :=
  payments_refine g source ability pool targets payments actions (ActivatedSource.snapshot source)
    prepared selections (ActivatedSource.refines source registered) prepare select ready capacity

noncomputable def programActions (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (selections : List Targets) (payment : interaction.ManaPool) : List Action := by
  classical
  exact if ActivatedCosts.eligible ability (ActivatedSource.snapshot source) = true ∧
      InteractionMana.Payable ability.cost.mana pool payment then
    choices source.id payment (accepted g ability.effect) selections
  else []

private theorem returns {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
  cases m using Result.cases <;> simp_all

/-- The non-mana payment menu is characterized by tap eligibility and exact
    affordability. Preparation success is derived, not a caller premise. -/
@[step] theorem program_payments (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action)
    (registered : source.card.val < 52) (program : spells.Program)
    (valid : activated.Ability.valid ability = .ok true) (effect : ability.effect = .Program program)
    (selections : alloc.vec.Vec Targets)
    (select : activated.target_selections (targetChoices ability.effect) (alloc.vec.Vec.deref targets) ⦃ r => r = selections ⦄)
    (ready : SharedTargets.Ready g)
    (capacity : actions.length + payments.length * selections.length + payments.length + selections.length < Usize.max) :
    paymentLoop g source ability pool targets payments actions 0#usize ⦃ r =>
      r.val = actions.val ++ payments.val.flatMap (programActions g source ability pool selections.val) ⦄ := by
  classical
  have total := fun payment => returns (ActivatedCosts.program_available ability
    (ActivatedSource.snapshot source) pool payment program valid effect)
  choose prepared returned laws using total
  have equivalent : actionsFor g source ability prepared selections.val =
      programActions g source ability pool selections.val := by
    funext payment
    have hb : (prepared payment).isSome = decide
        (ActivatedCosts.eligible ability (ActivatedSource.snapshot source) = true ∧
          InteractionMana.Payable ability.cost.mana pool payment) := by
      apply Bool.eq_iff_iff.mpr
      simpa using laws payment
    simp [actionsFor,programActions,hb]
  apply WP.spec_mono (registered_payments g source ability pool targets payments actions registered
    prepared selections (by intro payment _; rw [returned payment]; simp [WP.spec_ok]) select ready capacity)
  intro result hr
  simpa only [equivalent] using hr

@[step] theorem selected_program_payments (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action)
    (registered : source.card.val < 52) (program : spells.Program)
    (valid : activated.Ability.valid ability = .ok true) (effect : ability.effect = .Program program)
    (shape : program.targets = .None ∨ ∃ filter, program.targets = .One filter)
    (ready : SharedTargets.Ready g) (targetBound : targets.length < Usize.max)
    (capacity : let count := (ActivatedTargets.selectedList program.targets targets.val).length
      actions.length + payments.length * count + payments.length + count < Usize.max) :
    paymentLoop g source ability pool targets payments actions 0#usize ⦃ r =>
      r.val = actions.val ++ payments.val.flatMap
        (programActions g source ability pool (ActivatedTargets.selectedList program.targets targets.val)) ⦄ := by
  obtain ⟨selections,returned,values⟩ := returns (ActivatedTargets.selected
    (alloc.vec.Vec.deref targets) program.targets shape (by simpa [alloc.vec.Vec.deref,Slice.from_val] using targetBound))
  simp only [alloc.vec.Vec.deref,Slice.from_val] at values
  have selection : activated.target_selections (targetChoices ability.effect)
      (alloc.vec.Vec.deref targets) ⦃ r => r = selections ⦄ := by
    rw [effect]
    change activated.target_selections program.targets (alloc.vec.Vec.deref targets) ⦃ r => r = selections ⦄
    rw [returned]
    simp [WP.spec_ok]
  have length : selections.length = (ActivatedTargets.selectedList program.targets targets.val).length := by
    simpa using congrArg List.length values
  apply WP.spec_mono (program_payments g source ability pool targets payments actions registered program
    valid effect selections selection ready (by simpa only [length] using capacity))
  intro result hr
  simpa only [values,alloc.vec.Vec.deref,Slice.from_val] using hr

@[step] theorem catalog_program_payments (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action)
    (registered : source.card.val < 52) (program : spells.Program)
    (definition : (Mana.facts source.card).ability = .Activated ability)
    (effect : ability.effect = .Program program)
    (ready : SharedTargets.Ready g) (targetBound : targets.length < Usize.max)
    (capacity : let count := (ActivatedTargets.selectedList program.targets targets.val).length
      actions.length + payments.length * count + payments.length + count < Usize.max) :
    paymentLoop g source ability pool targets payments actions 0#usize ⦃ r =>
      r.val = actions.val ++ payments.val.flatMap
        (programActions g source ability pool (ActivatedTargets.selectedList program.targets targets.val)) ⦄ := by
  have valid := ActivatedRegistry.valid source.card registered ability definition
  have shape := ActivatedRegistry.program_shape source.card registered ability program definition effect
  apply selected_program_payments g source ability pool targets payments actions registered program valid effect _ ready targetBound capacity
  rcases shape.2 with damage | draw
  · exact Or.inr ⟨.AnyTarget,damage.1⟩
  · exact Or.inl draw.1

@[step] theorem mana_payments (g : Game) (source : Permanent) (kind : Fin 6)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action)
    (registered : source.card.val < 52)
    (payable : ∀ payment ∈ payments.val, InteractionMana.Payable ActivatedMana.zeroCost pool payment)
    (ready : SharedTargets.Ready g)
    (capacity : actions.length + payments.length + payments.length + 1 < Usize.max) :
    paymentLoop g source (ActivatedMana.basic (U8.ofNat kind.val (by scalar_tac))) pool targets payments actions 0#usize ⦃ r =>
      r.val = actions.val ++ payments.val.flatMap (fun payment =>
        if ActivatedCosts.eligible (ActivatedMana.basic (U8.ofNat kind.val (by scalar_tac)))
            (ActivatedSource.snapshot source) && decide ((InteractionMana.amounts pool)[kind.val]! < 65535) then
          [.Activate source.id payment .None] else []) ⦄ := by
  obtain ⟨paid,returned,available⟩ := returns (ActivatedMana.prepare_source kind (ActivatedSource.snapshot source) pool)
  obtain ⟨selections,selected,values⟩ := returns (ActivatedTargets.untargeted (alloc.vec.Vec.deref targets))
  have selection : activated.target_selections
      (targetChoices (ActivatedMana.basic (U8.ofNat kind.val (by scalar_tac))).effect)
      (alloc.vec.Vec.deref targets) ⦃ r => r = selections ⦄ := by
    change activated.target_selections .None (alloc.vec.Vec.deref targets) ⦃ r => r = selections ⦄
    rw [selected]
    simp [WP.spec_ok]
  have length : selections.length = 1 := by
    change selections.val.length = 1
    rw [values]
    rfl
  have boolean : paid.isSome =
      (ActivatedCosts.eligible (ActivatedMana.basic (U8.ofNat kind.val (by scalar_tac)))
        (ActivatedSource.snapshot source) && decide ((InteractionMana.amounts pool)[kind.val]! < 65535)) := by
    apply Bool.eq_iff_iff.mpr
    simpa using available
  apply WP.spec_mono (registered_payments g source (ActivatedMana.basic (U8.ofNat kind.val (by scalar_tac)))
    pool targets payments actions registered (fun _ => paid) selections
    (by intro payment member
        rw [ActivatedZeroCost.payable_only_zero pool payment (payable payment member),returned]
        simp [WP.spec_ok]) selection ready (by simpa only [length,Nat.mul_one] using capacity))
  intro result hr
  have equivalent : actionsFor g source (ActivatedMana.basic (U8.ofNat kind.val (by scalar_tac)))
      (fun _ => paid) selections.val = (fun payment =>
        if ActivatedCosts.eligible (ActivatedMana.basic (U8.ofNat kind.val (by scalar_tac)))
            (ActivatedSource.snapshot source) && decide ((InteractionMana.amounts pool)[kind.val]! < 65535) then
          [.Activate source.id payment .None] else []) := by
    funext payment
    simp [actionsFor,values,choices,ActivatedMana.basic,boolean]
    simp [List.filter_cons,accepted]
  simpa only [equivalent] using hr

@[step] theorem catalog_mana_payments (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target)
    (payments : alloc.vec.Vec interaction.ManaPool) (actions : alloc.vec.Vec Action)
    (registered : source.card.val < 52) (kind : U8) (amount : U16)
    (definition : (Mana.facts source.card).ability = .Activated ability)
    (effect : ability.effect = .Mana kind amount)
    (payable : ∀ payment ∈ payments.val, InteractionMana.Payable ability.cost.mana pool payment)
    (ready : SharedTargets.Ready g)
    (capacity : actions.length + payments.length + payments.length + 1 < Usize.max) :
    paymentLoop g source ability pool targets payments actions 0#usize ⦃ r =>
      r.val = actions.val ++ payments.val.flatMap (fun payment =>
        if ActivatedCosts.eligible ability (ActivatedSource.snapshot source) &&
            decide ((InteractionMana.amounts pool)[4]! < 65535) then
          [.Activate source.id payment .None] else []) ⦄ := by
  have shape := ActivatedRegistry.mana_shape source.card registered ability kind amount definition effect
  subst ability
  simpa using mana_payments g source (4 : Fin 6) pool targets payments actions registered payable ready capacity

#print axioms catalog_mana_payments
#print axioms mana_payments
#print axioms catalog_program_payments
#print axioms selected_program_payments
#print axioms program_payments
#print axioms registered_payments
#print axioms sorcery_same
#print axioms payments_refine
end SharedActivatedPayments
