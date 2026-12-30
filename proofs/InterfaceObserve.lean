import InterfaceInformation

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceObserve
open InterfaceInformation

def view (g : Game) (v : Player) (actions : alloc.vec.Vec Action) : Observation :=
  { viewer := v, actor := g.actor, active := g.active, turn := g.turn, phase := g.phase,
    life := Array.make 2#usize [(TurnCleanup.seatAt g .One).life,(TurnCleanup.seatAt g .Two).life],
    hand := (TurnCleanup.seatAt g v).hand,
    hand_sizes := Array.make 2#usize [alloc.vec.Vec.len (TurnCleanup.seatAt g .One).hand,
      alloc.vec.Vec.len (TurnCleanup.seatAt g .Two).hand],
    library_sizes := Array.make 2#usize [alloc.vec.Vec.len (TurnCleanup.seatAt g .One).library,
      alloc.vec.Vec.len (TurnCleanup.seatAt g .Two).library],
    boards := Array.make 2#usize [(TurnCleanup.seatAt g .One).board,(TurnCleanup.seatAt g .Two).board],
    graveyards := Array.make 2#usize [(TurnCleanup.seatAt g .One).graveyard,(TurnCleanup.seatAt g .Two).graveyard],
    priority_point := g.priority_point, mana := g.mana, stack := g.stack, triggers := g.triggers,
    combat := g.combat, first_damage_step := g.first_damage_step, early_participants := g.early_participants, mulligans := g.mulligans, mulligan_declarations := g.declarations,
    kept_hands := g.kept, outcome := g.outcome, actions }

@[simp] theorem player_eq (p q : Player) :
    Player.Insts.CoreCmpPartialEqPlayer.eq p q = .ok (decide (p = q)) := by
  cases p <;> cases q <;> simp [Player.Insts.CoreCmpPartialEqPlayer.eq,Player.read_discriminant]

theorem exact_view (g : Game) (v : Player) :
    Game.observe g v = (do
      let actions ← if v = g.actor then Game.legal_actions g else .ok (alloc.vec.Vec.new Action)
      .ok (view g v actions)) := by
  unfold Game.observe
  rw [OpeningTransition.player_index_exact]
  cases v <;> cases ha : g.actor <;>
    simp [Array.index_usize,OpeningTransition.actorIndex,
      InterfaceClone.cards_vec,InterfaceClone.permanents_vec,InterfaceClone.combat_vec,InterfaceClone.trigger_batch,
      InterfaceClone.clone_vec StackSpell.Insts.CoreCloneClone g.stack InteractionPriority.clone_spell,
      player_eq,InteractionPriority.same,ha,view,TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player]
  all_goals rfl

theorem view_equal {v g h} (e : Same v g h) (a : alloc.vec.Vec Action) :
    view g v a = view h v a := by
  have hh : ∀ p, alloc.vec.Vec.len (TurnCleanup.seatAt g p).hand =
      alloc.vec.Vec.len (TurnCleanup.seatAt h p).hand := by
    intro p; apply UScalar.eq_of_val_eq; exact e.hand_sizes p
  have hl : ∀ p, alloc.vec.Vec.len (TurnCleanup.seatAt g p).library =
      alloc.vec.Vec.len (TurnCleanup.seatAt h p).library := by
    intro p; apply UScalar.eq_of_val_eq; exact e.library_sizes p
  simp only [view,e.actor,e.active,e.turn,e.phase,e.life,e.hand,e.boards,e.graveyards,
    e.point,e.mana,e.stack,e.triggers,e.combat,e.first_step,e.early,e.mulligans,e.declarations,e.kept,e.outcome,hh,hl]

theorem menus_equal {v g h decks decks'} (e : Same v g h) (hv : v = g.actor)
    (hg : DeploymentInvariant.Inv decks g) (hh : DeploymentInvariant.Inv decks' h) :
    Game.legal_actions g = Game.legal_actions h := by
  obtain ⟨a,ha,hma⟩ := InterfaceClone.returns (InterfaceMenu.total hg)
  obtain ⟨b,hb,hmb⟩ := InterfaceClone.returns (InterfaceMenu.total hh)
  have he := menu_unique (menu_transport e hv hma) hmb
  have hab : a = b := by apply alloc.vec.Vec.ext; exact he
  rw [ha,hb,hab]

/-- Current observations and actor-dependent menus are invariant under every
    change to unauthorized data; terminal and nonactor views are included. -/
theorem noninterference {v g h decks decks'} (e : Same v g h)
    (hg : DeploymentInvariant.Inv decks g) (hh : DeploymentInvariant.Inv decks' h) :
    Game.observe g v = Game.observe h v := by
  rw [exact_view,exact_view]
  by_cases hv : v = g.actor
  · have hv' : v = h.actor := hv.trans e.actor
    rw [if_pos hv,if_pos hv']
    rw [menus_equal e hv hg hh]
    congr 1
    funext a
    rw [view_equal e a]
  · have hv' : v ≠ h.actor := by simpa [e.actor] using hv
    simp only [hv,hv',↓reduceIte,bind_ok,bind_tc_eq]
    rw [view_equal e]

theorem total {v g decks} (h : DeploymentInvariant.Inv decks g) :
    ∃ o, Game.observe g v = .ok o := by
  rw [exact_view]
  by_cases hv : v = g.actor
  · obtain ⟨a,ha,_⟩ := InterfaceClone.returns (InterfaceMenu.total h)
    simp [hv,ha,bind_tc_eq]
  · simp [hv,bind_tc_eq]

end InterfaceObserve
