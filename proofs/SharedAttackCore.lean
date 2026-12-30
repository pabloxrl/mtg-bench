import SharedAttackAPI
import SharedTurnCore
import SharedTapCore
import SharedExactFrame

open Aeneas Aeneas.Std mtg_engine
namespace SharedAttackCore
open OpeningTransition InteractionActivation

def declared (g : Game) (p : Permanent) (index : Usize) (tapped : Bool)
    (combat : alloc.vec.Vec Combat) : Game :=
  {g with seats := g.seats.set (actorIndex g.actor) {seat g with board := (seat g).board.set index {p with tapped}},combat}

theorem tapped (decks : Player → cards.Deck) (g : Game) (before : SharedTurnCore.Core decks g)
    (live : g.outcome = none) (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (p : Permanent) (index : Usize) (tapped : Bool) (combat : alloc.vec.Vec Combat)
    (selected : (seat g).board.val[index.val]? = some p) :
    SharedTurnCore.Core decks (declared g p index tapped combat) := by
  let paid : activated.Paid := ⟨g.mana[0],tapped⟩
  let after := declared g p index tapped combat
  have changed := SharedTapCore.committed decks g p index paid selected before.toExact
  have core : SharedExactState.Core decks after :=
    SharedExactFrame.preserves decks _ after changed rfl rfl rfl rfl
  have budget := SharedPotential.reset decks after core.inventory core.resources.1 empty mana
  have frame : SharedDeclarationFrame.Frame g after := by
    refine ⟨⟨rfl,?_⟩,?_,?_⟩
    · intro i
      fin_cases i <;> cases actor : g.actor <;>
        simp [after,declared,seat,actorIndex,actor,Array.set_val_eq]
    · intro i
      fin_cases i <;> cases actor : g.actor <;>
        simp [after,declared,seat,actorIndex,actor,Array.set_val_eq]
    · intro types
      exact SharedTapBoard.predicates g p index paid selected
        (fun q => SharedBoardTypeFrames.key q = true) (by intros; assumption) types
  exact SharedTurnCore.retained decks g after before live ⟨core,budget⟩
    ⟨before.protocol.active,before.protocol.pending,before.protocol.triggerActor,before.protocol.ordinary⟩ frame

theorem domain (decks : Player → cards.Deck) (g : Game) (before : SharedTurnCore.Core decks g)
    (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (combat : g.combat.length ≤ 240) (pending : g.triggers.pending.val = []) : SharedAttackAPI.AttackDomain g := by
  have boards := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  refine ⟨combat,point,phase,live,?_,?_,pending⟩
  · cases actor : g.actor
    · simpa [TwoDeck.atPlayer,TwoDeck.player,actor] using boards 0
    · simpa [TwoDeck.atPlayer,TwoDeck.player,actor] using boards 1
  · cases actor : g.actor
    · simpa [TwoDeck.atPlayer,TwoDeck.player,actor] using before.board 0
    · simpa [TwoDeck.atPlayer,TwoDeck.player,actor] using before.board 1

@[step] theorem applies (decks : Player → cards.Deck) (g : Game) (before : SharedTurnCore.Core decks g)
    (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (combat : g.combat.length ≤ 240) (pending : g.triggers.pending.val = [])
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (id : U8) (member : Action.Attack id ∈ SharedAttackAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ SharedTurnCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedAttackAPI.attack g (domain decks g before live phase point combat pending) id combat member)
  rintro r ⟨ok,index,p,board,cs,hi,selected,hid,hboard,hcs,state⟩
  have sameSeat : DeploymentAPI.seat g = InteractionActivation.seat g := DeploymentAPI.activation_seat g
  have boardEq : board = (seat g).board.set index
      {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance} := by
    apply alloc.vec.Vec.ext
    simpa only [alloc.vec.Vec.set_val_eq,sameSeat] using hboard
  rw [sameSeat] at selected
  have kept := tapped decks g before live empty mana p index
    (!(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance) cs selected
  exact ⟨ok,by simpa only [state,boardEq,sameSeat,declared] using kept⟩

#print axioms tapped
#print axioms applies
end SharedAttackCore
