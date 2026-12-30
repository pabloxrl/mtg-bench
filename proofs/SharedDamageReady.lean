import SharedDamageCore
import SharedEventBounds

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageReady

theorem effects_ready (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after)
    (before : SharedDamageBudget.Ready g (first.val + second.val)) : SharedDamageBudget.Ready after 0 := by
  cases targets with
  | None => subst after; exact SharedDamageBudget.weaken g _ 0 before (by omega)
  | One target =>
    exact SharedDamageBudget.weaken after _ 0
      (SharedDamageBudget.effect_ready g after target first second.val before effect) (by omega)
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact SharedDamageBudget.effect_ready middle after b second 0
      (by simpa using SharedDamageBudget.effect_ready g middle a first second.val before one) two

theorem frame (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) : SharedDamageBudget.Frame g after := by
  cases targets with
  | None => subst after; exact ⟨by cases g; rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  | One target => exact SharedDamageBudget.effect_frame g after target first effect
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact SharedDamageBudget.frame_trans g middle after
      (SharedDamageBudget.effect_frame g middle a first one)
      (SharedDamageBudget.effect_frame middle after b second two)

/-- Outstanding physical spell cards reserve their graveyard slot. This bound
uses inventory conservation through ordered effects, not a forty-object limit. -/
theorem zone_lengths (decks : Player → cards.Deck) (g after : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none) (top : g.stack.val = rest.val ++ [spell])
    (before : SharedInventory.Conserved decks g)
    (effect : SharedDamageBudget.Effects (InteractionStack.popped g rest) spell.targets first second after)
    (player : Player) :
    (SharedInventory.inventory after player).length + (if spell.controller = player then 1 else 0) = 40 := by
  have same := (SharedDamageInventory.effects _ after spell.targets first second effect player).length_eq
  have total := SharedInventory.total decks g before player
  have popped : SharedInventory.inventory (InteractionStack.popped g rest) player ++
      (if spell.controller = player then [spell.card] else []) = SharedInventory.inventory g player := by
    by_cases equal : spell.controller = player <;>
      simp [SharedInventory.inventory,ActivatedInventory.stackCards,InteractionStack.popped,top,
        List.filter_append,List.map_append,List.append_assoc,equal,ordinary]
  have length := congrArg List.length popped
  by_cases equal : spell.controller = player <;> simp [equal] at length ⊢ <;> omega

/-- Recipe resources and physical inventory discharge the entire cleanup
obligation for compact damage; only incoming damage arithmetic and combat
geometry remain to be provided by the turn/control invariant. -/
theorem composition (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none) (top : g.stack.val = rest.val ++ [spell])
    (before : SharedObjectCore.Core decks g)
    (damage : SharedDamageBudget.Ready g (first.val + second.val))
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    SharedDamagePost.Composition (InteractionStack.popped g rest) spell first second := by
  refine ⟨damage,?_⟩
  intro after effect
  have ready := effects_ready _ after spell.targets first second effect damage
  have shaped := frame _ after spell.targets first second effect
  have resource := SharedDamageResources.effects _ after spell.targets first second effect
    (SharedDamageResources.popped g rest spell top ⟨before.resources,before.recipe,before.events,before.temporary⟩)
  have total := zone_lengths decks g after rest spell first second ordinary top before.inventory effect
  have graves : ∀ i : Fin 2, after.seats.val[i.val].graveyard.length ≤ 40 := by
    have zero := total .One
    have one := total .Two
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,TwoDeck.atPlayer,TwoDeck.player] at zero one
    intro i
    fin_cases i
    · change after.seats[0].graveyard.val.length ≤ 40; omega
    · change after.seats[1].graveyard.val.length ≤ 40; omega
  refine ⟨⟨⟨SharedEventBounds.capture_room after resource.events resource.resources.1 resource.resources.2.1,
    fun i => (ready i).bound,graves,fun i => (ready i).cards,fun i => (ready i).ids,
    fun i => (ready i).toughness⟩,fun i => (ready i).unique,?_,?_⟩,?_⟩
  · rw [shaped.1]; exact combat
  · rw [shaped.1]; exact blockers
  · have owner := total spell.controller
    simp only [ite_true] at owner
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at owner
    change (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val.length < 40
    omega

#print axioms composition
end SharedDamageReady
