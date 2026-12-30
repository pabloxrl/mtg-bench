import ActivatedLegalBounds

open Aeneas Aeneas.Std mtg_engine
namespace LegacyPlain

def Plain (g : Game) : Prop := SpellPhysical.Physical g ∧ SpellCounterBound.Bounded 0 g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Plain g ⦄ :=
  WP.spec_and (SpellPhysical.initialized seed decks) (SpellCounterBound.initialized seed decks)

theorem post (g pruned : Game) (plain : Plain g) (effect : ActivatedPost.Post g pruned) : Plain pruned := by
  obtain ⟨s0,s1,h0,h1,frame,_⟩ := effect
  have sub0 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false) g.seats.val[0].board.val
  have sub1 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false) g.seats.val[1].board.val
  rw [← h0.2.2.2.2] at sub0
  rw [← h1.2.2.2.2] at sub1
  rw [frame]
  constructor <;> intro i <;> fin_cases i <;>
    simp [ActivatedPost.cleared,Array.set_val_eq]
  · intro p hp; exact plain.1 0 p (sub0.subset hp)
  · intro p hp; exact plain.1 1 p (sub1.subset hp)
  · intro p hp; have h := plain.2 0 p (sub0.subset hp); omega
  · intro p hp; have h := plain.2 1 p (sub1.subset hp); omega

@[step] theorem resolves (g : Game) (spell : StackSpell) (source : U8) (program : spells.Program)
    (payload : spell.ability = some (source,program))
    (selected : ActivatedRegistry.SelectedProgram program)
    (domain : ActivatedPost.Composition g spell program) (plain : Plain g) :
    Game.resolve_spell g spell ⦃ r => Plain r ⦄ := by
  rw [ActivatedResolution.dispatch g spell source program payload]
  apply WP.spec_mono (ActivatedPost.resolve g spell program source payload
    domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,executed,cleaned,state⟩
  have afterPlain : Plain after :=
    ⟨SpellPhysical.preserved g after spell program _ _ failed
      (ActivatedRegistry.no_allocation program selected) plain.1 executed,
     SpellCounterBound.preserved 0 g after spell program _ _ failed
      (ActivatedRegistry.no_counters program selected) plain.2 executed⟩
  have prunedPlain := post after pruned afterPlain cleaned
  rw [state]
  simp only [SpellProgram.finish]
  split_ifs <;> exact prunedPlain

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (domain : ActivatedComposition.Domain decks g) (plain : Plain g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r => Plain r.2 ⦄ := by
  apply WP.spec_mono (ActivatedLegalBounds.board_preserves decks g id payment targets domain
    (fun p => p.token = none ∧ p.plus_one_counters.val ≤ 0)
    (by intro p tapped h; exact h) (fun i p hp => ⟨plain.1 i p hp,plain.2 i p hp⟩)
    live priority member capacity)
  intro r h
  exact ⟨fun i p hp => (h.2 i p hp).1,fun i p hp => (h.2 i p hp).2⟩

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedComposition.Domain decks g)
    (bounds : ActivatedBoardFrames.Bounded g) (plain : Plain g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (topAbility : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val → ∃ source program, spell.ability = some (source,program))
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Plain r.2 ⦄ := by
  obtain ⟨temporary,damageRoom,lands⟩ := ActivatedBoardFrames.components g bounds
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.inventory domain.identities domain.legacy domain.triggers_empty live priority)
  have resolver : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Plain r ⦄ := by
    intro rest spell stack
    obtain ⟨source,program,payload⟩ := topAbility rest spell stack
    have present : spell ∈ g.stack.val := by rw [← stack]; simp
    obtain ⟨registered,ability,definition,effect⟩ := domain.payload spell present source program payload
    have selected := ActivatedRegistry.program_shape spell.card registered ability program definition effect
    have boundary := ActivatedDomain.popped decks g domain.inventory domain.allocation domain.identities
      rest spell stack.symm temporary (fun i p hp => by have h := plain.2 i p hp; omega) (by
        intro i p hp
        have card := ActivatedInventory.supported_legacy decks g domain.inventory domain.legacy
          (if i.val = 0 then Player.One else Player.Two) p.card
        apply card
        fin_cases i <;> simp [ActivatedInventory.inventory,InteractionInventory.seatCards,TwoDeck.atPlayer,TwoDeck.player]
        all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))) combat blockers
    have composition := ActivatedDomain.composition (InteractionStack.popped g rest) spell program boundary selected (ActivatedDamageBound.margin g damageRoom 1 (by decide))
    exact resolves (InteractionStack.popped g rest) spell source program payload selected composition plain
  exact InteractionPass.resolves_actor_stable g actions Plain
    live actual (by simpa only [order] using member) (domain.protocol.owner priority) passed nonempty resolver
    (fun _ _ valid => valid)


#print axioms passes
#print axioms resolves
#print axioms announces
end LegacyPlain
