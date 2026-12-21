import DeploymentResolveState
import InteractionEndCombat

open Aeneas Aeneas.Std mtg_engine
namespace DeploymentResolveInvariant
open OpeningTransition

theorem abstract_result {decks g} (h : DeploymentInvariant.Inv decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (stack : g.stack.val = rest.val ++ [spell])
    (board : alloc.vec.Vec Permanent) (next : U8) (number : next.val = g.next_id.val + 1)
    (cards : board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val ++
      [⟨g.next_id,spell.card,false,true,0#u16,spells.Temporary.NONE⟩]) :
    TwoDeck.abstract {InteractionStack.popped g rest with
      seats := g.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board},
      next_id := next, actor := g.active} =
      DeploymentResolveState.resolve (TwoDeck.abstract g)
        (rest.val.map (fun spell => (spell.card.val,TwoDeck.player spell.controller)))
        (TwoDeck.player spell.controller) spell.card.val := by
  cases controller : spell.controller <;>
    simp [TwoDeck.abstract,DeploymentResolveState.resolve,DeploymentResolveState.seat,
      InteractionStack.popped,TwoDeck.atPlayer,TwoDeck.player,TwoDeck.seat,TwoDeck.permanent,
      actorIndex,Array.set_val_eq,number,cards,stack,controller,InteractionEndCombat.active h,spells.Temporary.NONE,keywords.Keywords.NONE]
  all_goals
    funext p
    cases p <;> simp [cards,controller,TwoDeck.atPlayer,TwoDeck.player,TwoDeck.permanent,spells.Temporary.NONE,keywords.Keywords.NONE]

theorem stack_supported {decks g} (h : DeploymentInvariant.Inv decks g)
    (spell : StackSpell) (member : spell ∈ g.stack.val) : spell.card.val < 46 := by
  have valid := h.valid
  rcases valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,support,_⟩
  exact (support (spell.card.val,TwoDeck.player spell.controller) (List.mem_map.mpr ⟨spell,member,rfl⟩)).1

/-- Resolving a supported creature removes exactly the popped card from stack
    inventory and allocates its fresh permanent under its controller. -/
@[step] theorem resolves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (stack : g.stack.val = rest.val ++ [spell])
    (creature : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      TurnPreserve.Inv decks {r with actor := r.active} ∧
      InteractionResolver.CreatureResult (InteractionStack.popped g rest) spell r ⦄ := by
  have supported := stack_supported h.toInv spell (by rw [stack]; simp)
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have nonland : ¬TwoDeck.land spell.card.val := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,support,_⟩
    exact (support _ (List.mem_map.mpr ⟨spell,member,rfl⟩)).2
  have selected : ∀ c : Fin 46,
      (∀ a b, (Mana.facts (Usize.ofNat c.val (by scalar_tac))).ability ≠ .Damage a b) →
      (∀ p, (Mana.facts (Usize.ofNat c.val (by scalar_tac))).ability ≠ .Spell p) →
      ¬TwoDeck.land c.val → c.val < 34 := by
    intro c
    fin_cases c <;> simp [Mana.facts,Mana.catalog,cards.CATALOG,TwoDeck.land]
    all_goals aesop
    all_goals first | exact ⟨0#u16,rfl⟩ | exact ⟨1#u16,rfl⟩
  have card : spell.card.val < 34 := selected ⟨spell.card.val,supported⟩ creature program nonland
  have stack' : (TwoDeck.abstract g).stack =
      rest.val.map (fun s => (s.card.val,TwoDeck.player s.controller)) ++ [(spell.card.val,TwoDeck.player spell.controller)] := by
    simp [TwoDeck.abstract,stack]
  have cap := DeploymentResolveState.capacity h.valid h.budget stack'
  have board : (TwoDeck.atPlayer (InteractionStack.popped g rest).seats (TwoDeck.player spell.controller)).board.length < Usize.max := by
    have bound := (h.valid.1 (TwoDeck.player spell.controller)).2.2.2.2.2.1
    have big : 40 < Usize.max := by scalar_tac
    simp only [TwoDeck.abstract,TwoDeck.seat,List.length_map] at bound
    exact lt_of_le_of_lt bound big
  apply WP.spec_mono (InteractionResolution.creature_resolves (InteractionStack.popped g rest) spell supported creature program board (by
    change g.next_id.val < 255
    change g.next_id.val < 80 at cap
    omega))
  intro r effect
  refine ⟨?_,effect⟩
  obtain ⟨board,next,number,cards,frame⟩ := effect
  rw [frame]
  change TurnPreserve.Inv decks {InteractionStack.popped g rest with
    seats := g.seats.set (actorIndex spell.controller)
      {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board},
    next_id := next, actor := g.active}
  have abstract := abstract_result h.toInv rest spell stack board next number cards
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rw [abstract]
    apply DeploymentResolveState.valid h.valid h.budget ?_ ?_ ?_ _ _ _ stack' card
    · cases hp : g.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase]
    · cases hp : g.phase <;> cases hw : g.priority_point <;>
        simp_all [TwoDeck.abstract,TwoDeck.phase,InteractionInvariant.HasPriority]
    · simp [TwoDeck.abstract,live]
  · rw [abstract]
    exact DeploymentResolveState.budget h.budget _ _ _
  · rw [abstract]
    exact DeploymentResolveState.clock h.clock _ _ _
  · have added := SpellResourceAllocation.allocated g spell.controller
      {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board}
      ⟨g.next_id,spell.card,false,true,0#u16,spells.Temporary.NONE⟩ h.resources rfl cards rfl
    exact SpellResourceAllocation.seats_eq _ _ added rfl
  · rw [abstract]
    exact DeploymentResolveState.draws h.draws _ _ _
  · have added := SpellBoardTypes.allocated g spell.controller
      {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board}
      ⟨g.next_id,spell.card,false,true,0#u16,spells.Temporary.NONE⟩ h.permanents
      (DeploymentState.positive_toughness ⟨spell.card.val,card⟩) cards
    exact SpellBoardTypes.seats_eq _ _ added rfl

/-- The actual resolving second pass restores active priority after creature allocation. -/
@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (passed : g.priority.passed = true)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (stack : g.stack.val = rest.val ++ [spell])
    (creature : ∀ a b, (Mana.facts spell.card).ability ≠ .Damage a b)
    (program : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  have resolve : ∀ (otherRest : alloc.vec.Vec StackSpell) (otherSpell : StackSpell),
      otherRest.val ++ [otherSpell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g otherRest) otherSpell ⦃ r =>
        TurnPreserve.Inv decks {r with actor := r.active} ⦄ := by
    intro otherRest otherSpell order
    have lists := List.append_inj' (order.trans stack) (by simp)
    have sameSpell : otherSpell = spell := by simpa using lists.2
    have sameRest : otherRest = rest := (alloc.vec.Vec.eq_iff _ _).mpr lists.1
    subst otherSpell
    subst otherRest
    apply WP.spec_mono (resolves h phase priority live rest spell stack creature program)
    exact fun _ hr => hr.1
  apply WP.spec_mono (InteractionPass.resolves g actions
    (fun r => TurnPreserve.Inv decks {r with actor := r.active}) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv phase priority) passed
    (by simp [alloc.vec.Vec.length,stack]) resolve)
  rintro ⟨result,r⟩ ⟨ok,resolved,valid,frame⟩
  exact ⟨ok,frame ▸ valid⟩

end DeploymentResolveInvariant
