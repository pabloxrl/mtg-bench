import TriggerDeathScan

open Aeneas Aeneas.Std mtg_engine
namespace TriggerDeathCapture
noncomputable section

@[step] theorem second_seat (g : Game) (dt : Array Bool 240#usize)
    (room : g.triggers.pending.length + g.seats[1].board.length < Usize.max)
    (cards : ∀ p ∈ g.seats[1].board.val, p.card.val < 60)
    (identities : ∀ p ∈ g.seats[1].board.val, p.id.val < 240)
    (toughness : ∀ p ∈ g.seats[1].board.val, PermanentToughness.Bounds p) :
    triggers.Game.remove_lethal_with_triggers_loop0 g dt 1#usize ⦃ r =>
      ∃ batch, r = {g with triggers := batch} ∧
        batch.pending.val = g.triggers.pending.val ++ TriggerDeathScan.entries dt .Two g.seats[1].board.val ⦄ := by
  unfold triggers.Game.remove_lethal_with_triggers_loop0
  unfold loop
  simp only [triggers.Game.remove_lethal_with_triggers_loop0.body,
    show 1#usize < 2#usize by decide,show ¬ 1#usize = 0#usize by decide,↓reduceIte,bind_ok]
  step with TriggerDeathScan.scan g dt 1#usize .Two (by decide) g.seats[1] rfl room cards identities toughness
    as ⟨fields,batch,pending,result⟩
  rw [result]
  simp only [TriggerLegacyDeaths.fields]
  step as ⟨next,nextEq⟩
  have nextTwo : next = 2#usize := by scalar_tac
  subst next
  unfold loop
  simp only [triggers.Game.remove_lethal_with_triggers_loop0.body,
    show ¬ 2#usize < 2#usize by decide,↓reduceIte,bind_ok,WP.spec_ok]
  exact ⟨batch,rfl,pending⟩

/-- Both seats are scanned before either board is removed. Pending captures
retain board order; later APNAP placement uses the recorded controllers. -/
@[step] theorem both (g : Game) (dt : Array Bool 240#usize)
    (room : g.triggers.pending.length + g.seats[0].board.length + g.seats[1].board.length < Usize.max)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 60)
    (identities : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id.val < 240)
    (toughness : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, PermanentToughness.Bounds p) :
    triggers.Game.remove_lethal_with_triggers_loop0 g dt 0#usize ⦃ r =>
      ∃ batch, r = {g with triggers := batch} ∧
        batch.pending.val = g.triggers.pending.val ++ TriggerDeathScan.entries dt .One g.seats[0].board.val ++
          TriggerDeathScan.entries dt .Two g.seats[1].board.val ⦄ := by
  unfold triggers.Game.remove_lethal_with_triggers_loop0
  unfold loop
  simp only [triggers.Game.remove_lethal_with_triggers_loop0.body,
    show 0#usize < 2#usize by decide,↓reduceIte,bind_ok]
  step with TriggerDeathScan.scan g dt 0#usize .One (by decide) g.seats[0] rfl (by omega)
    (cards 0) (identities 0) (toughness 0) as ⟨fields,batch,pending,result⟩
  rw [result]
  simp only [TriggerLegacyDeaths.fields]
  step as ⟨next,nextEq⟩
  have nextOne : next = 1#usize := by scalar_tac
  subst next
  change triggers.Game.remove_lethal_with_triggers_loop0 {g with triggers := batch} dt 1#usize ⦃ r => _ ⦄
  have added := TriggerDeathScan.entries_bound dt .One g.seats[0].board.val
  have secondRoom : batch.pending.length + g.seats[1].board.length < Usize.max := by
    simp only [alloc.vec.Vec.length] at room ⊢
    rw [pending,List.length_append]
    omega
  step with second_seat {g with triggers := batch} dt secondRoom (cards 1) (identities 1) (toughness 1)
    as ⟨after,complete,result,pendingTwo⟩
  refine ⟨complete,result,?_⟩
  rw [pendingTwo,pending]

#print axioms second_seat
#print axioms both
end
end TriggerDeathCapture
