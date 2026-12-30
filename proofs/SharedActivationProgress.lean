import SharedActivationCostProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivationProgress
open SharedProgressRank OpeningTransition InteractionActivation
open ActivatedPotential (total credit)
noncomputable section

theorem program (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (targets : Targets) (program : spells.Program) (stack : alloc.vec.Vec StackSpell)
    (selected : (seat g).board.val[index.val]? = some p)
    (tokens : TokenCapacity.program program = 0)
    (pushed : stack.val = g.stack.val ++
      [{card := p.card,controller := g.actor,targets,ability := some (p.id,program)}])
    (spent : 12 * credit paid.tapped + 3 * total paid.pool + 12 ≤
      12 * credit p.tapped + 3 * total (pool g)) :
    withPass {SharedTapBoard.committed g p index paid with stack := stack} < withPass g := by
  have payment := SharedTapProgress.committed g p index paid selected
  have delta : priority {SharedTapBoard.committed g p index paid with stack := stack} =
      priority (SharedTapBoard.committed g p index paid) + 10 := by
    simp [priority,TokenCapacity.remaining,TokenCapacity.stack,futureEvents,futureStack,
      SharedTapBoard.committed,pushed,tokens,alloc.vec.Vec.length]
    omega
  unfold withPass
  rw [delta]
  split <;> split <;> omega

theorem effect (g r : Game) (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (registered : ∀ p ∈ (seat g).board.val, p.card.val < 60)
    (h : ActivatedAnnounceEffect.Effect g id payment targets r) :
    withPass r < withPass g := by
  obtain ⟨p,ability,paid,index,stack,present,identity,definition,cost,targetsLegal,selected,result,state⟩ := h
  have legacy := SharedActivationPrograms.legacy_handle p.card (registered p present) ability definition
  rw [state]
  cases effect : ability.effect with
  | Mana kind amount =>
    have shape := ActivatedRegistry.mana_shape p.card legacy ability kind amount definition effect
    have untapped : p.tapped = false := by
      have eligible := cost.1
      cases tapped : p.tapped <;> simp_all [ActivatedCosts.eligible,ActivatedSource.snapshot,ActivatedMana.basic]
    have tapped : paid.tapped = true := by simpa [shape,ActivatedMana.basic] using cost.2.2.1
    have amounts := cost.2.2.2
    rw [effect] at amounts
    have length : (InteractionMana.amounts (pool g)).length = 6 := by simp [InteractionMana.amounts]
    have produced : total paid.pool = total (pool g) + 1 := by
      simp [total,amounts.2.2.2,length]; omega
    have same : paid = ⟨paid.pool,true⟩ := by cases paid; simp_all
    simp only [ActivatedExecution.StackResult,effect] at result
    subst stack
    change withPass (SharedTapBoard.committed g p index paid) < withPass g
    rw [same]
    exact SharedTapProgress.mana g p index paid.pool selected untapped produced
  | Program prog =>
    have spent := SharedActivationCostProgress.program_spent p.card legacy ability prog
      (ActivatedSource.snapshot p) (pool g) payment paid definition effect cost
    have tokens := (SharedActivationPrograms.credits p.card (registered p present) ability prog definition effect).1
    exact program g p index paid targets prog stack selected tokens (by simpa [ActivatedExecution.StackResult,effect] using result) spent

@[step] theorem legal (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets) (actions : alloc.vec.Vec Action)
    (before : SharedSpendingCore.Core decks g) (protocol : SharedProtocol.Valid g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (member : Action.Activate id payment targets ∈ actions.val) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r => withPass r.2 < withPass g ⦄ := by
  apply WP.spec_mono (SharedActivationSpec.announces decks g id payment targets actions before protocol priority live menu member)
  intro r h
  apply effect g r.2 id payment targets ?_ h
  intro p present
  cases actor : g.actor
  · exact before.board 0 p (by simpa [seat,actorIndex,actor] using present)
  · exact before.board 1 p (by simpa [seat,actorIndex,actor] using present)

#print axioms program
#print axioms effect
#print axioms legal
end
end SharedActivationProgress
