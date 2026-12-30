import SharedFragmentCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedFragmentReadiness
open SharedInventoryFragment (Held)
noncomputable section

theorem physical (decks : Player → cards.Deck) (g : Game) (held : Held)
    (inventory : SharedInventoryFragment.Conserved decks g held) :
    ∀ i : Fin 2, g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
      g.seats.val[i.val].graveyard.length ≤ 40 := by
  have zero := SharedInventoryFragment.total decks g held inventory .One
  have one := SharedInventoryFragment.total decks g held inventory .Two
  simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,TwoDeck.atPlayer,TwoDeck.player] at zero one
  intro i
  fin_cases i
  · change g.seats[0].hand.val.length + g.seats[0].library.val.length + g.seats[0].graveyard.val.length ≤ 40; omega
  · change g.seats[1].hand.val.length + g.seats[1].library.val.length + g.seats[1].graveyard.val.length ≤ 40; omega

theorem targets {decks g held tokens counters temporary}
    (core : SharedFragmentCore.Core decks g held tokens counters temporary) : SharedTargets.Ready g := by
  have resources := SharedFragmentCore.resources core
  refine ⟨SharedObjectBounds.boards g core.fresh resources.2.1,core.board,?_⟩
  intro i
  fin_cases i
  · exact InteractionIdentity.board_unique g core.fresh .One
  · exact InteractionIdentity.board_unique g core.fresh .Two

/-- Readiness for every shared family uses the current instruction's unspent
reservation, including inside ordinary programs whose physical card is held. -/
theorem instruction {decks g held tokens counters temporary}
    (core : SharedFragmentCore.Core decks g held tokens counters temporary)
    (spell : StackSpell) (instruction : spells.Instruction)
    (safe : SharedTemporaryInstruction.Safe instruction)
    (tokenRoom : TokenCapacity.instruction instruction ≤ tokens)
    (counterRoom : CounterCapacity.instruction instruction ≤ counters)
    (damage : ∀ source slot amount, instruction = .Damage source slot (.Fixed amount) →
      ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.damage.val + amount.val ≤ 65535) :
    SharedInstruction.Ready g spell instruction := by
  have resources := SharedFragmentCore.resources core
  have boards := SharedObjectBounds.boards g core.fresh resources.2.1
  have zones := physical decks g held core.inventory
  have reserve := core.reserved
  unfold SharedInstructionCredits.Reserved at reserve
  cases instruction with
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount => exact ⟨targets core,damage source slot amount rfl⟩
  | Draw binding quantity =>
    have bound := zones (OpeningTransition.actorFin spell.controller)
    cases controller : spell.controller <;>
      simp [SharedInstruction.Ready,TwoDeck.atPlayer,TwoDeck.player,
        OpeningTransition.actorFin,OpeningTransition.actorIndex,controller] at bound ⊢ <;> omega
  | Destroy slot =>
    exact ⟨boards,fun i => by have bound := zones i; omega,core.board,
      SharedEventBounds.capture_room g core.events core.fresh resources.2.1⟩
  | Modify slot change =>
    refine ⟨boards,?_⟩
    intro i p member
    have bound := SharedTemporaryFragment.bounded decks g held temporary core.inventory core.stats i p member
    unfold SharedTemporaryInstruction.Safe at safe
    unfold SpellTemporaryBounds.Stats at bound
    unfold SpellModify.Safe
    omega
  | AddCounters slot quantity =>
    cases quantity with
    | Fixed amount =>
      apply SharedObjectBounds.counter_safe g amount
      simp only [CounterCapacity.instruction] at counterRoom
      omega
  | CreateTokens binding definition quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [TokenCapacity.instruction] at tokenRoom
      have board : (TokenAllocation.seatAt g spell.controller).board.length ≤ 240 := by
        cases spell.controller
        · exact boards 0
        · exact boards 1
      have big : 480 ≤ Usize.max := by scalar_tac
      constructor <;> omega

theorem deaths {decks g held tokens counters temporary}
    (core : SharedFragmentCore.Core decks g held tokens counters temporary) : TriggerDeathRemoval.Ready g := by
  have resources := SharedFragmentCore.resources core
  have zones := physical decks g held core.inventory
  refine ⟨SharedEventBounds.capture_room g core.events core.fresh resources.2.1,
    SharedObjectBounds.boards g core.fresh resources.2.1,fun i => by have bound := zones i; omega,
    core.board,?_,?_⟩
  · intro i p member
    have mem : p.id.val ∈ InteractionIdentity.ids g := by
      fin_cases i <;> simp only [InteractionIdentity.ids,List.mem_append]
      · exact Or.inl (List.mem_map.mpr ⟨p,member,rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨p,member,rfl⟩)
    have below := core.fresh.below p.id.val mem
    have cap := resources.2.1
    unfold TokenCapacity.Budget at cap
    omega
  · intro i p member
    have bound := SharedTemporaryFragment.bounded decks g held temporary core.inventory core.stats i p member
    have counters := SharedObjectBounds.counter_bound g resources.2.2 i p member
    exact (SharedCharacteristicBounds.toughness p (core.board i p member) counters
      ⟨bound.2.2.1,by have upper := bound.2.2.2; omega⟩).1


theorem cleanup {decks g held tokens counters temporary}
    (core : SharedFragmentCore.Core decks g held tokens counters temporary)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    SharedCleanup.Ready g :=
  ⟨deaths core,(targets core).unique,combat,blockers⟩

theorem ordinary_post {decks g tokens counters temporary} (spell : StackSpell)
    (core : SharedFragmentCore.Core decks g (SharedInventoryFragment.ordinary spell) tokens counters temporary)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    SharedOrdinaryPost.Ready g spell := by
  refine ⟨cleanup core combat blockers,?_⟩
  have total := SharedInventoryFragment.total decks g (SharedInventoryFragment.ordinary spell) core.inventory spell.controller
  simp [SharedInventoryFragment.ordinary,SharedInventory.inventory,SpellDestroy.seatInventory] at total
  change (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).graveyard.val.length < 40
  omega

#print axioms cleanup
#print axioms ordinary_post
#print axioms instruction
#print axioms deaths
end
end SharedFragmentReadiness
