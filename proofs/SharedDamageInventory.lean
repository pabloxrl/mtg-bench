import SharedDamagePost
import SharedInventoryResolution

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageInventory

theorem damage (g after : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount after) :
    ∀ player, (SharedInventory.inventory after player).Perm (SharedInventory.inventory g player) := by
  have conserved := SpellConservation.damage g after target amount effect
  apply SharedInventory.seats_conserve g after (by rw [conserved.1])
  intro player
  cases player
  · exact conserved.2 0
  · exact conserved.2 1

theorem effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) :
    ∀ player, (SharedInventory.inventory after player).Perm (SharedInventory.inventory g player) := by
  cases targets with
  | None => subst after; exact fun _ => List.Perm.refl _
  | One target => exact damage g after target first effect
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact fun player => (damage middle after b second two player).trans (damage g middle a first one player)

/-- The compact two-target damage path conserves physical cards across the
popped spell, ordered damage, simultaneous deaths and captured death triggers. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none) (registered : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Damage first second)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedInventory.Conserved decks g)
    (domain : SharedDamagePost.Composition (InteractionStack.popped g rest) spell first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedInventory.Conserved decks r ⦄ := by
  apply WP.spec_mono (SharedDamagePost.resolves _ spell first second ordinary registered definition domain)
  rintro r ⟨after,pruned,effect,post,state⟩ player
  have perm := (SharedInventoryResolution.ordinary_post after pruned spell post player).trans
    ((effects (InteractionStack.popped g rest) after spell.targets first second effect player).append_right _)
  have popped : SharedInventory.inventory (InteractionStack.popped g rest) player ++
      (if spell.controller = player then [spell.card] else []) = SharedInventory.inventory g player := by
    by_cases same : spell.controller = player <;>
      simp [SharedInventory.inventory,ActivatedInventory.stackCards,InteractionStack.popped,top,
        List.filter_append,List.map_append,List.append_assoc,same,ordinary]
  rw [popped] at perm
  rw [state]
  unfold InteractionDamageResolution.finish
  split_ifs <;> exact perm.trans (before player)

#print axioms resolves
end SharedDamageInventory
