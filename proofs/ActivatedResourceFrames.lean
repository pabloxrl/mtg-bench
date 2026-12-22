import ActivatedResource
import SpellResourceAllocation

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResourceFrames
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

/-- Announcement changes costs and stack, but retains combat records, the
    current turn/window and both libraries. -/
structure Frame (g r : Game) : Prop where
  combat : r.combat = g.combat
  turn : r.turn = g.turn
  point : r.priority_point = g.priority_point
  library : ∀ i : Fin 2, r.seats.val[i.val].library = g.seats.val[i.val].library
  active : r.active = g.active
  objects : ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SpellObjects.key).Sublist
    (r.seats.val[i.val].board.val.map SpellObjects.key)
  life : ∀ i : Fin 2, r.seats.val[i.val].life = g.seats.val[i.val].life
  phase : r.phase = g.phase
  first : r.first_damage_step = g.first_damage_step
  early : r.early_participants = g.early_participants

theorem paid_keys (board : alloc.vec.Vec Permanent) (index : Usize)
    (source : Permanent) (tapped : Bool) (selected : board.val[index.val]? = some source) :
    (board.set index {source with tapped}).val.map SpellObjects.key = board.val.map SpellObjects.key := by
  have hn := (List.getElem?_eq_some_iff.mp selected).1
  have he := (List.getElem?_eq_some_iff.mp selected).2
  simp only [alloc.vec.Vec.set_val_eq, List.map_set]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_set]
    split
    · rename_i eq
      subst j
      simpa only [List.getElem_map,SpellObjects.key] using congrArg SpellObjects.key he.symm
    · rfl

theorem paid_stats (board : alloc.vec.Vec Permanent) (index : Usize)
    (source : Permanent) (tapped : Bool) (selected : board.val[index.val]? = some source) :
    (board.set index {source with tapped}).val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) = board.val.map (fun p => (p.temporary.power.val,p.temporary.toughness.val)) := by
  have hn := (List.getElem?_eq_some_iff.mp selected).1
  have he := (List.getElem?_eq_some_iff.mp selected).2
  simp only [alloc.vec.Vec.set_val_eq, List.map_set]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_set]
    split
    · rename_i eq
      subst j
      simpa only [List.getElem_map] using congrArg (fun p => (p.temporary.power.val,p.temporary.toughness.val)) he.symm
    · rfl

theorem committed (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (stack : alloc.vec.Vec StackSpell) (selected : (seat g).board.val[index.val]? = some p)
    (budget : SpellResource.Budget g) :
    SpellResource.Budget {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with board := (seat g).board.set index {p with tapped := paid.tapped}},
      mana := g.mana.set (actorIndex g.actor) paid.pool,stack,priority := {g.priority with passed := false}} := by
  apply SpellResourceAllocation.statistics_eq g _ budget
  · have stats := paid_stats (seat g).board index p paid.tapped selected
    cases actor : g.actor <;>
      simp [SpellResource.objects,List.map_append,actorIndex,seat,actor,Array.set_val_eq] at stats ⊢
    all_goals rw [stats]
  · cases actor : g.actor <;> simp [SpellResource.graveCredit,actorIndex,seat,actor,Array.set_val_eq]

@[step] theorem preserves (g : Game) (p : Permanent) (payment : interaction.ManaPool)
    (targets : Targets) (ability : activated.Ability) (source : activated.Source)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (budget : SpellResource.Budget g)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Activate p.id payment targets ∈ actions.val)
    (hb : (seat g).board.length ≤ 40) (member : p ∈ (seat g).board.val)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (ha : activated.Card.activation p.card = .ok (some ability))
    (hs : Permanent.activation_source p = .ok source)
    (hp : activated.Ability.prepare ability source (pool g) payment = .ok (some paid))
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ SpellResource.Budget r.2 ∧ Frame g r.2 ⦄ := by
  apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp capacity)
  intro r hr
  obtain ⟨ok,index,stack,selected,result,state⟩ := hr
  refine ⟨ok,?_,?_⟩
  · rw [state]
    exact committed g p index paid stack selected budget
  · rw [state]
    refine ⟨rfl,rfl,rfl,?_,rfl,?_,?_,rfl,rfl,rfl⟩
    · intro i
      fin_cases i <;> cases actor : g.actor <;> simp [seat,actorIndex,actor,Array.set_val_eq]
    · have keys := paid_keys (seat g).board index p paid.tapped selected
      intro i
      fin_cases i <;> cases actor : g.actor <;>
        simp [seat,actorIndex,actor,Array.set_val_eq] at keys ⊢
      all_goals rw [keys]
    · intro i
      fin_cases i <;> cases actor : g.actor <;> simp [seat,actorIndex,actor,Array.set_val_eq]

#print axioms paid_stats
#print axioms committed
#print axioms preserves
end ActivatedResourceFrames
