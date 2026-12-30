import SharedGlobalDeclarations

open Aeneas Aeneas.Std mtg_engine
namespace SharedDeclarationSpec
open SharedGlobal OpeningTransition

/-- One attacker is appended, with its source tapped exactly when vigilance
is absent. All other fields are retained by the final state equation. -/
def Attack (g : Game) (id : U8) (r : Game) : Prop :=
  ∃ (n : Usize) (p : Permanent) (board : alloc.vec.Vec Permanent) (combat : alloc.vec.Vec Combat),
    n.val < (InteractionActivation.seat g).board.val.length ∧
    (InteractionActivation.seat g).board.val[n.val]? = some p ∧ p.id = id ∧
    board.val = (InteractionActivation.seat g).board.val.set n.val
      {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance} ∧
    combat.val = g.combat.val ++ [SharedAttackAPI.newCombat id] ∧
    r = {g with seats := g.seats.set (actorIndex g.actor) {InteractionActivation.seat g with board}, combat}

/-- Each blocker appends to the selected attacker's ordered blockers and adds
one zero allocation. Other combat records and game fields are retained. -/
def Block (g : Game) (blocker attacker : U8) (r : Game) : Prop :=
  ∃ (n : Usize) (c : Combat) (blockers : alloc.vec.Vec U8) (assigned : alloc.vec.Vec U16) (combat : alloc.vec.Vec Combat),
    n.val < g.combat.val.length ∧ g.combat.val[n.val]? = some c ∧ c.attacker = attacker ∧
    blockers.val = c.blockers.val ++ [blocker] ∧ assigned.val = c.assigned.val ++ [0#u16] ∧
    combat.val = g.combat.val.set n.val {c with blockers, assigned, blocked := true} ∧
    r = {g with combat}

@[step] theorem attack (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (id : U8) (member : Action.Attack id ∈ SharedAttackAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => Attack g id r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  have geometry := SharedGlobal.geometry decks g before
  have domain := SharedAttackCore.domain (playerDecks decks) g before.state live phase point geometry.combat (before.pending noPriority)
  apply WP.spec_mono (SharedAttackAPI.attack g domain id geometry.combat member)
  exact fun r h => h.2

@[step] theorem block (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (blocker attacker : U8) (member : Action.Block blocker attacker ∈ SharedBlockAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => Block g blocker attacker r.2 ⦄ := by
  apply WP.spec_mono (SharedBlockAPI.block g (SharedGlobalDeclarations.blockDomain decks g before live phase point) blocker attacker member)
  exact fun r h => h.2

#print axioms attack
#print axioms block
end SharedDeclarationSpec
