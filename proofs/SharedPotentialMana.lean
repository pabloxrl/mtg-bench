import SharedPotential
import SharedManaExecution
import ActivatedPotentialFrame

open Aeneas Aeneas.Std mtg_engine
namespace SharedPotentialMana
open OpeningTransition InteractionActivation
open ActivatedPotential (total credit)
noncomputable section

theorem committed (g : Game) (p : Permanent) (index : Usize) (next : interaction.ManaPool)
    (selected : (seat g).board.val[index.val]? = some p) (untapped : p.tapped = false)
    (produced : total next = total (pool g) + 1) (budget : SharedPotential.Budget g) :
    SharedPotential.Budget {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with board := (seat g).board.set index {p with tapped := true}},
      mana := g.mana.set (actorIndex g.actor) next,priority := {g.priority with passed := false}} := by
  have boards := ActivatedPotentialFrame.board_credit (seat g).board.val index.val p true selected
  have funding : credit true + total next = credit p.tapped + total (pool g) := by
    simp [credit,untapped,produced,Nat.add_comm]
  cases actor : g.actor <;>
    simp [SharedPotential.Budget,SharedPotential.potential,SharedPotential.unspent,
      actorIndex,seat,actor,Array.set_val_eq,alloc.vec.Vec.set_val_eq,pool,TwoDeck.atPlayer,TwoDeck.player] at boards funding budget ⊢
  all_goals omega

@[step] theorem activates (g : Game) (id : U8) (actions : alloc.vec.Vec Action)
    (budget : SharedPotential.Budget g) (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.ActivateMana id ∈ actions.val)
    (boardBound : (seat g).board.length ≤ 240)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (available : Action.ActivateMana id ∈ InteractionManaMenu.menu (pool g) (seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ SharedPotential.Budget r.2 ⦄ := by
  apply WP.spec_mono (SharedManaExecution.activates g id actions live holder menu legal boardBound unique available)
  rintro r ⟨ok,index,p,next,selected,identity,coordinates,state⟩
  obtain ⟨q,present,identity',usable⟩ := (InteractionManaMenu.menu_membership _ _ _).mp available
  have same : p = q := unique p (List.mem_of_getElem? selected) q present (identity.trans identity'.symm)
  have untapped : p.tapped = false := by simpa [same] using usable.2.1
  have produced : total next = total (pool g) + 1 := by
    have length : (InteractionMana.amounts (pool g)).length = 6 := by simp [InteractionMana.amounts]
    cases color : (Mana.facts p.card).color <;>
      simp [InteractionManaMenu.kind,color] at coordinates
    all_goals simp [total,coordinates,length] <;> omega
  refine ⟨ok,?_⟩
  rw [state]
  exact committed g p index next selected untapped produced budget

#print axioms committed
#print axioms activates
end
end SharedPotentialMana
