import Composition

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResources

/-- Six coordinates retain color and colorless mana separately. -/
def pool (g : Game) (p : Player) : List Nat :=
  InteractionMana.amounts (TwoDeck.atPlayer g.mana (TwoDeck.player p))

def total (xs : List Nat) (n : Nat) : Nat :=
  ((List.range n).map fun i => xs[i]!).sum

@[simp] theorem total_succ (xs : List Nat) (n : Nat) :
    total xs (n+1) = total xs n + xs[n]! := by
  simp [total,List.range_succ]

theorem conservation (before paid after : List Nat) (n : Nat)
    (h : ∀ i, i < n → after[i]! + paid[i]! = before[i]!) :
    total after n + total paid n = total before n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    simp only [total_succ]
    omega

theorem cost_total (cost : registry.ManaCost) (payment : interaction.ManaPool) (n : Nat)
    (h : ∀ i, i < n → InteractionMana.required cost i ≤ (InteractionMana.amounts payment)[i]!) :
    total (InteractionMana.amounts payment) n = InteractionMana.genericPaid cost payment n +
      ((List.range n).map (InteractionMana.required cost)).sum := by
  induction n with
  | zero => simp [total,InteractionMana.genericPaid]
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    simp only [total_succ,InteractionMana.genericPaid_succ,List.range_succ,List.map_append,
      List.sum_append,List.map_singleton,List.sum_singleton]
    omega

theorem total_increment (xs : List Nat) (index n : Nat) (bound : index < xs.length) :
    total (xs.set index (xs[index]! + 1)) n = total xs n + (if index < n then 1 else 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_succ,total_succ,ih]
    by_cases same : n = index
    · subst n
      simp [List.getElem!_eq_getElem?_getD,List.getElem?_set,bound,Nat.add_assoc]
    · have value : (xs.set index (xs[index]! + 1))[n]! = xs[n]! := by
        simp [List.getElem!_eq_getElem?_getD,List.getElem?_set,same]
      rw [value]
      split_ifs <;> omega

/-- A mana ability adds one unit of the source's color without using the stack. -/
theorem activation_pool {g id r} (h : InteractionManaInvariant.Effect g id r) :
    r.stack = g.stack ∧
    ∀ p, total (pool r p) 6 = total (pool g p) 6 + (if p = g.actor then 1 else 0) := by
  obtain ⟨n,source,next,lookup,identity,available,amounts,frame⟩ := h
  have kind : (InteractionManaMenu.kind source.card).val < 6 := by
    unfold InteractionManaMenu.kind
    cases (Mana.facts source.card).color <;> decide
  have bound : (InteractionManaMenu.kind source.card).val <
      (InteractionMana.amounts (InteractionActivation.pool g)).length := by
    simpa [InteractionMana.amounts] using kind
  have sum := total_increment (InteractionMana.amounts (InteractionActivation.pool g))
    (InteractionManaMenu.kind source.card).val 6 bound
  rw [← amounts,if_pos kind] at sum
  refine ⟨by rw [frame],?_⟩
  intro p
  rw [frame]
  cases actor : g.actor <;> cases p <;>
    simp_all [pool,TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,
      Array.set_val_eq,InteractionActivation.pool]

/-- Casting removes exactly the announced payment from the actor's existing
pool. It leaves every board unchanged and retains the other player's pool. -/
theorem cast_resources {g i payment targets r}
    (h : InteractionActionEffect.Cast g i payment targets r) :
    (∀ p, (TurnCleanup.seatAt r p).board = (TurnCleanup.seatAt g p).board) ∧
    (∀ p, p ≠ g.actor → pool r p = pool g p) ∧
    total (pool r g.actor) 6 + total (InteractionMana.amounts payment) 6 = total (pool g g.actor) 6 ∧
    total (InteractionMana.amounts payment) 6 =
      (Mana.facts (DeploymentAPI.seat g).hand.val[i.val]!).cost.generic.val +
      ((List.range 6).map (InteractionMana.required (Mana.facts (DeploymentAPI.seat g).hand.val[i.val]!).cost)).sum := by
  obtain ⟨hand,stack,next,generic,coordinates,cards,spells,frame⟩ := h
  have sum := conservation (InteractionMana.amounts (InteractionActivation.pool g))
    (InteractionMana.amounts payment) (InteractionMana.amounts next) 6 (fun j hj => (coordinates j hj).2)
  have cost := cost_total (Mana.facts (DeploymentAPI.seat g).hand.val[i.val]!).cost payment 6
    (fun j hj => (coordinates j hj).1)
  rw [generic] at cost
  refine ⟨?_,?_,?_,cost⟩
  · intro p
    rw [frame]
    cases actor : g.actor <;> cases p <;>
      simp [TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
        OpeningTransition.actorIndex,DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,actor]
  · intro p different
    rw [frame]
    cases actor : g.actor <;> cases p <;>
      simp_all [pool,TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,Array.set_val_eq]
  · rw [frame]
    cases actor : g.actor <;>
      simpa [pool,TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,Array.set_val_eq,InteractionActivation.pool,actor] using sum

/-- Both casting forms use the same resource law, with target choices retained
in the independent stack effect. -/
@[step] theorem paid {decks g} (h : InterfaceSafety.Domain decks g) (actor : Player)
    (i : Usize) (payment : interaction.ManaPool) :
    Game.apply g actor (.CastPaid i payment) ⦃ r => r.1 = .Ok () →
      InteractionActionEffect.Cast g i payment .None r.2 ∧
      total (pool r.2 g.actor) 6 + total (InteractionMana.amounts payment) 6 = total (pool g g.actor) 6 ⦄ := by
  apply WP.spec_mono (Composition.step_refines h actor (.CastPaid i payment))
  intro r step accepted
  have effect := step.1.2.2 accepted
  exact ⟨effect,(cast_resources effect).2.2.1⟩

@[step] theorem targeted {decks g} (h : InterfaceSafety.Domain decks g) (actor : Player)
    (i : Usize) (payment : interaction.ManaPool) (targets : Targets) :
    Game.apply g actor (.CastTargeted i payment targets) ⦃ r => r.1 = .Ok () →
      InteractionActionEffect.Cast g i payment targets r.2 ∧
      total (pool r.2 g.actor) 6 + total (InteractionMana.amounts payment) 6 = total (pool g g.actor) 6 ⦄ := by
  apply WP.spec_mono (Composition.step_refines h actor (.CastTargeted i payment targets))
  intro r step accepted
  have effect := step.1.2.2 accepted
  exact ⟨effect,(cast_resources effect).2.2.1⟩

end InteractionResources
