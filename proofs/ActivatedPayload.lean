import ActivatedRegistry
import ActivatedInventory

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPayload
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

/-- Captured programs retain their registered definition after the source leaves. -/
def Supported (stack : List StackSpell) : Prop :=
  ∀ spell ∈ stack, ∀ source program, spell.ability = some (source,program) →
    spell.card.val < 52 ∧ ∃ ability,
      (Mana.facts spell.card).ability = .Activated ability ∧ ability.effect = .Program program

theorem append (stack : List StackSpell) (supported : Supported stack)
    (p : Permanent) (controller : Player) (targets : Targets) (ability : activated.Ability) (program : spells.Program)
    (registered : p.card.val < 52) (definition : (Mana.facts p.card).ability = .Activated ability)
    (effect : ability.effect = .Program program) :
    Supported (stack ++ [{card := p.card,controller,targets,ability := some (p.id,program)}]) := by
  intro spell member source captured payload
  simp only [List.mem_append,List.mem_singleton] at member
  rcases member with old | rfl
  · exact supported spell old source captured payload
  · cases payload
    exact ⟨registered,ability,definition,effect⟩

theorem popped (rest : List StackSpell) (spell : StackSpell) (supported : Supported (rest ++ [spell])) :
    Supported rest := by
  intro entry member source program payload
  exact supported entry (List.mem_append_left _ member) source program payload

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Supported g.stack.val ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  simp [Supported,h.stack]

@[step] theorem preserves (g : Game) (p : Permanent) (payment : interaction.ManaPool)
    (targets : Targets) (ability : activated.Ability) (source : activated.Source)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (supported : Supported g.stack.val)
    (registered : p.card.val < 52)
    (definition : (Mana.facts p.card).ability = .Activated ability)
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
      r.1 = .Ok () ∧ Supported r.2.stack.val ⦄ := by
  apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp capacity)
  intro r hr
  obtain ⟨ok,index,stack,selected,result,state⟩ := hr
  refine ⟨ok,?_⟩
  rw [state]
  change Supported stack.val
  cases effect : ability.effect with
  | Mana kind amount =>
    simp only [ActivatedExecution.StackResult,effect] at result
    rw [result]; exact supported
  | Program program =>
    simp only [ActivatedExecution.StackResult,effect] at result
    rw [result]
    exact append g.stack.val supported p g.actor targets ability program registered definition effect

#print axioms preserves
#print axioms append
#print axioms popped
#print axioms initialized
end ActivatedPayload
