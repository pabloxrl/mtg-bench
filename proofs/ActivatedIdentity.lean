import ActivatedInventory
import InteractionIdentity

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedIdentity
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

@[step] theorem preserves (g : Game) (p : Permanent) (payment : interaction.ManaPool)
    (targets : Targets) (ability : activated.Ability) (source : activated.Source)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (fresh : InteractionIdentity.Fresh g)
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
      r.1 = .Ok () ∧ InteractionIdentity.Fresh r.2 ⦄ := by
  apply WP.spec_mono (ActivatedInventory.preserves_identities g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp capacity)
  intro r hr
  refine ⟨hr.1,?_⟩
  apply InteractionIdentity.retained g r.2 fresh hr.2.1
  have one := congrArg (List.map UScalar.val) (hr.2.2 .One)
  have two := congrArg (List.map UScalar.val) (hr.2.2 .Two)
  have same : InteractionIdentity.ids r.2 = InteractionIdentity.ids g := by
    simpa [InteractionIdentity.ids,TwoDeck.atPlayer,TwoDeck.player,List.map_map,Function.comp_def]
      using congrArg₂ List.append one two
  rw [same]

#print axioms preserves
end ActivatedIdentity
