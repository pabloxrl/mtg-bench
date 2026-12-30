import SharedEffectAPI
import SharedGlobalObserve

open Aeneas Aeneas.Std mtg_engine
namespace SharedEffectReplay

/-- Each typed call has the independent accepted effect or leaves the complete
state unchanged. Initialization and invariant preservation are theorem results,
not assumptions attached to individual steps in this history specification. -/
inductive History : Game → List (Player × Action) → Game → Prop where
  | nil (g : Game) : History g [] g
  | cons {g p action result middle requests last} : SharedEffectAPI.ResultSpec g p action result middle →
      History middle requests last → History g ((p,action)::requests) last

@[step] theorem history (decks : Fin 2 → cards.Deck) (g : Game) (before : SharedGlobal.Inv decks g)
    (requests : List (Player × Action)) :
    InterfaceReplay.replay g requests ⦃ last => History g requests last ∧ SharedGlobal.Inv decks last ⦄ := by
  induction requests generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro (History.nil g) before
  | cons request requests ih =>
    unfold InterfaceReplay.replay
    step with SharedEffectAPI.applies decks g before request.1 request.2 as ⟨result,middle,effect,preserved⟩
    apply WP.spec_mono (ih middle preserved)
    exact fun last tail => ⟨History.cons effect tail.1,tail.2⟩

/-- Complete initialized shared action/menu/observation composition for the
fixed forty-card constructors. Progress and runtime diagnostics are independently
checked by SharedCompletion and SharedSafeReplay. -/
@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (requests : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g requests) ⦃ last =>
      (∃ initial, OpeningInvariant.Inv (OpeningRound.get decks) initial ∧ History initial requests last) ∧
      SharedGlobal.Inv (OpeningRound.get decks) last ∧
      (Game.legal_actions last ⦃ actions => SharedInterfaceMenu.Menu last actions.val ⦄) ∧
      (∀ (player : Player) (action : Action), Game.apply last player action ⦃ r =>
        SharedEffectAPI.ResultSpec last player action r.1 r.2 ∧ SharedGlobal.Inv (OpeningRound.get decks) r.2 ⦄) ∧
      (∀ viewer : Player, Game.observe last viewer ⦃ observation => SharedGlobalObserve.ObservationSpec last viewer observation ⦄) ⦄ := by
  step with OpeningInvariant.initialized seed decks as ⟨g,opened⟩
  step with history (OpeningRound.get decks) g (fun _ => SharedGlobal.opening _ _ opened) requests as ⟨last,path,preserved⟩
  exact ⟨⟨g,opened,path⟩,preserved,SharedGlobalMenu.total _ last preserved,
    fun player action => SharedEffectAPI.applies _ last preserved player action,
    fun viewer => SharedGlobalObserve.observes _ last preserved viewer⟩

#print axioms history
#print axioms initialized
end SharedEffectReplay
