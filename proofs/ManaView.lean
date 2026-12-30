import ManaViewMenu

open Aeneas Aeneas.Std mtg_engine
namespace ManaView
open ManaObservation InteractionDecisionProjection

/-- Legacy payment projection uses the active player's hand. This is separate
from the deciding player's explicit pool-payment and instant timing semantics. -/
theorem hand_color {decks g} (h : DeploymentInvariant.Inv decks g)
    (mono : DeploymentInvariant.Monochrome (decks (TwoDeck.player g.active)))
    (c : cards.Card) (hc : c ∈ (TurnCleanup.seatAt g g.active).hand.val) :
    ManaChoices.Monocolor (ManaGame.boardAt g g.active) (Mana.facts c).color := by
  have color : (Mana.facts c).color = TwoDeck.deckColor (decks (TwoDeck.player g.active)) := by
    apply DeploymentInvariant.deck_color _ mono
    apply (h.valid.1 (TwoDeck.player g.active)).1.mem_iff.mp
    simp only [TwoDeck.abstract,TwoDeck.allCards,TwoDeck.seat,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨c,hc,rfl⟩))))
  rw [color]
  exact DeploymentInvariant.monocolor h mono

def menu_view (g : Game) : Result (List Decision) := do
  let actions ← Game.legal_actions g
  .ok (decisions actions.val)

/-- Actual source-ID menus may differ. The comparison retains all non-mana
choices exactly, and all activation occurrences with real choice witnesses. -/
theorem actual_menus {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h) :
    menu_view g = menu_view h := by
  obtain ⟨a,ha,hma⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total _ _ hg)
  obtain ⟨b,hb,hmb⟩ := InterfaceClone.returns (ActivatedGlobalMenu.total _ _ hh)
  simp only [menu_view,ha,hb,bind_ok]
  rw [menu_transport e hg hma hmb]

theorem corresponding {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h)
    (left right : alloc.vec.Vec Action) (lm : Game.legal_actions g = .ok left)
    (rm : Game.legal_actions h = .ok right) (action : Action) (member : action ∈ left.val) :
    ∃ other ∈ right.val, decision action = decision other ∧
      Game.apply h h.actor other ⦃ r => r.1 = .Ok () ⦄ := by
  have ml := ActivatedGlobalMenu.total _ _ hg
  have mr := ActivatedGlobalMenu.total _ _ hh
  rw [lm,WP.spec_ok] at ml
  rw [rm,WP.spec_ok] at mr
  obtain ⟨other,member',same⟩ := offered (menu_transport e hg ml mr) member
  refine ⟨other,member',same,?_⟩
  have live : h.outcome = none := by
    cases outcome : h.outcome with
    | none => rfl
    | some result => simp [InterfaceMenu.Menu,outcome] at mr; rw [mr] at member'; simp at member'
  apply WP.spec_mono (InterfaceSafety.accepted hh live right.val mr other member')
  exact fun _ h => h.1

def vector (v : alloc.vec.Vec Permanent) : alloc.vec.Vec Permanent :=
  alloc.vec.Vec.from (board v.val) (by simpa [board] using v.property)

/-- This explicit comparison projection retains every authorized observation
field, stack, pool and decision label. It abstracts basic-source tap identity;
it is not equality of raw observations or raw activation-ID menus. -/
def project (o : Observation) : Observation × List Decision × Nat × Nat :=
  ({o with
      boards := Array.make 2#usize [vector o.boards.val[0],vector o.boards.val[1]],
      actions := alloc.vec.Vec.new Action},decisions o.actions.val,
    ManaGame.ready o.boards.val[0].val,ManaGame.ready o.boards.val[1].val)

theorem view_equal {g h} (e : Same g h) (viewer : Player)
    (left right : alloc.vec.Vec Action) (labels : decisions left.val = decisions right.val) :
    project (InterfaceObserve.view g viewer left) = project (InterfaceObserve.view h viewer right) := by
  have hb : ∀ p, vector (TurnCleanup.seatAt g p).board = vector (TurnCleanup.seatAt h p).board := by
    intro p
    apply alloc.vec.Vec.ext
    simp only [vector,alloc.vec.Vec.from_val]
    exact (e.boards p).1
  have hr : ∀ p, ManaGame.ready (TurnCleanup.seatAt g p).board.val = ManaGame.ready (TurnCleanup.seatAt h p).board.val := by
    intro p; exact (e.boards p).2
  simp only [project,InterfaceObserve.view,e.actor,e.active,e.turn,e.phase,e.life,e.hand,
    e.library,e.graveyard,e.combat,e.mulligans,e.declarations,e.kept,e.outcome,e.first_step,e.early,
    e.priority_point,e.mana,e.stack,e.triggers,labels,
    Array.make_val,List.getElem_cons_zero,List.getElem_cons_succ,hb,hr]

theorem observations {decks decks' g h} (e : Same g h)
    (hg : InterfaceSafety.Domain decks g) (hh : InterfaceSafety.Domain decks' h) (viewer : Player) :
    (do let o ← Game.observe g viewer; .ok (project o)) =
      (do let o ← Game.observe h viewer; .ok (project o)) := by
  obtain ⟨o,ho,actions,hmenu,hview⟩ := InterfaceClone.returns (Composition.observation_refines hg viewer)
  obtain ⟨o',ho',actions',hmenu',hview'⟩ := InterfaceClone.returns (Composition.observation_refines hh viewer)
  have labels : decisions actions.val = decisions actions'.val := by
    by_cases hv : viewer = g.actor
    · have hv' : viewer = h.actor := hv.trans e.actor
      simp only [hv,↓reduceIte] at hmenu
      simp only [hv',↓reduceIte] at hmenu'
      exact menu_transport e hg hmenu hmenu'
    · have hv' : viewer ≠ h.actor := by simpa only [e.actor] using hv
      simp only [hv,↓reduceIte] at hmenu
      simp only [hv',↓reduceIte] at hmenu'
      rw [hmenu,hmenu']
  rw [ho,ho']
  simp only [bind_tc_eq,bind_ok,hview,hview']
  rw [view_equal e viewer actions actions' labels]

/-- Constructors and actual histories supply both validity domains. The
comparison relation retains explicit priority, stack and pool agreement. -/
theorem initialized (seed seed' : U64) (decks decks' : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (legacy' : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks')))
    (xs ys : List (Player × Action)) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial xs
        let initial' ← Game.new seed' decks'
        let h ← InterfaceReplay.replay initial' ys
        .ok (g,h)) ⦃ r => Same r.1 r.2 →
      menu_view r.1 = menu_view r.2 ∧
      ∀ viewer, (do let o ← Game.observe r.1 viewer; .ok (project o)) =
        (do let o ← Game.observe r.2 viewer; .ok (project o)) ⦄ := by
  step with Composition.initial_refines seed decks legacy as ⟨initial,hi,hinit⟩
  step with Composition.history_refines hinit xs as ⟨g,hg,hvalid⟩
  step with Composition.initial_refines seed' decks' legacy' as ⟨initial',hi',hinit'⟩
  step with Composition.history_refines hinit' ys as ⟨h,hh,hvalid'⟩
  intro he
  exact ⟨actual_menus he hvalid hvalid',observations he hvalid hvalid'⟩

end ManaView
