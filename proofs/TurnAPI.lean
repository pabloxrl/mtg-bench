import TurnCleanup
import TurnMenus
import DeploymentInvariant

open Aeneas Aeneas.Std mtg_engine
namespace TurnAPI
open OpeningActions OpeningTransition DeploymentAPI

theorem terminal_menu (g : Game) (ho : g.outcome.isSome = true) :
    Game.legal_actions g = .ok (alloc.vec.Vec.new Action) := by
  simp [Game.legal_actions, core.option.Option.is_some, ho]

/-- Terminal absorption applies to every action and either caller, and frames
    all fields, including RNG and turn. -/
theorem terminal_absorbing (g : Game) (ho : g.outcome.isSome = true)
    (p : Player) (a : Action) :
    Game.apply g p a = .ok (.Err .GameOver, g) ∧
      Game.legal_actions g = .ok (alloc.vec.Vec.new Action) :=
  ⟨OpeningAPI.game_over g p a ho, terminal_menu g ho⟩

def EndEffect (g r : Game) : Prop :=
  ∃ pool : interaction.ManaPool, InteractionMana.amounts pool = List.replicate 6 0 ∧
    r = {g with
      actor := g.active, priority_point := some .EndStep,
      mana := Array.repeat 2#usize pool, priority := ⟨g.active,g.active,false⟩}

/-- Main two's empty-stack second pass opens end-step priority. Cleanup is
    reached only after the later end-step window closes. -/
@[step] theorem pass_main2 (g : Game) (d : Domain g) (hp : g.phase = .Main2)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ EndEffect g r.2 ⦄ := by
  obtain ⟨actions,actual,order⟩ := InteractionEffects.exact_result _ _ (domain_menu g d)
  have member : Action.Pass ∈ actions.val := by
    rw [order]
    exact (domain_membership g d _).mpr ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),rfl⟩
  refine InteractionPass.advances g actions (EndEffect g) d.outcome actual member d.holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ ?_
  · intro pool zero
    rw [InteractionBoundaries.main_two
      {g with actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active, passed := false}}
      d.point hp, WP.spec_ok]
    exact ⟨pool,zero,rfl⟩
  · rintro r ⟨pool,zero,rfl⟩
    exact d.triggers_empty

def discarded (g : Game) (hand graveyard : alloc.vec.Vec cards.Card) : Game :=
  {g with seats := g.seats.set (actorIndex g.actor) {seat g with hand, graveyard}}

theorem cleanup_triggers {g r : Game} (he : TurnCleanup.Effect g r) :
    r.triggers = g.triggers := by
  unfold TurnCleanup.Effect InteractionCleanup.Effect at he
  split at he
  · subst r
    rfl
  · obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := he
    rfl

theorem discard (g : Game) (hp : g.phase = .Cleanup) (point : g.priority_point = none) (ho : g.outcome = none)
    (hb : ∀ p, (TurnCleanup.seatAt g p).board.length ≤ 40)
    (hh : ∀ p, (TurnCleanup.seatAt g p).hand.length ≤ 40)
    (hl : ∀ p, (TurnCleanup.seatAt g p).library.length ≤ 40)
    (hg : (seat g).graveyard.length ≤ 40)
    (ht : g.turn.val < 83) (emptyTriggers : g.triggers.pending.val = []) (i : Usize) (hi : i.val < (seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧
      ∃ hand graveyard,
        hand.val = (seat g).hand.val.eraseIdx i.val ∧
        graveyard.val = (seat g).graveyard.val ++ [(seat g).hand.val[i.val]!] ∧
        TurnCleanup.Effect (discarded g hand graveyard) r.2 ⦄ := by
  have hhand : (seat g).hand.length ≤ 40 := by
    cases ha : g.actor <;> simpa [seat,OpeningRound.get,actorFin,TurnCleanup.seatAt,InteractionCleanup.seatAt,
      TwoDeck.atPlayer,TwoDeck.player,actorIndex,ha] using hh g.actor
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with TurnMenus.discard_menu_spec g hp ho point (hh g.actor) emptyTriggers as ⟨actions,ha⟩
  rw [contains_refines]
  have heSeat : TwoDeck.atPlayer g.seats (TwoDeck.player g.actor) = seat g := by
    cases hact : g.actor <;> simp [TwoDeck.atPlayer,TwoDeck.player,seat,OpeningRound.get,actorFin,actorIndex,hact]
  have hm : Action.Discard i ∈ actions.val := by
    rw [ha,heSeat]
    simp only [List.mem_append,List.mem_singleton]
    left
    exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr hi,by simp⟩
  simp only [alloc.vec.Vec.deref, Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok]
  rw [player_index_exact]
  simp only [bind_ok]
  have hidx := actor_index_bound g.actor
  step as ⟨old,back,hold,hback⟩
  have heold : old = seat g := by
    cases hac : g.actor <;> simpa [hac,seat,OpeningRound.get,actorFin,actorIndex] using hold
  rw [heold]
  step with CardMoves.remove_spec (seat g).hand i hi hhand as ⟨c,hand,hc,hhandout⟩
  rw [hback]
  step as ⟨old2,back2,hold2,hback2⟩
  have heold2 : old2 = {seat g with hand} := by
    simpa [Array.set_val_eq,hidx] using hold2
  rw [heold2]
  step as ⟨graveyard,hgrave⟩
  simp only [hback2]
  have hset : (g.seats.set (actorIndex g.actor) {seat g with hand}).set
      (actorIndex g.actor) {seat g with hand,graveyard} =
      (discarded g hand graveyard).seats := by
    apply Aeneas.Std.Array.ext
    simp [discarded,Array.set_val_eq,List.set_set]
  rw [hset]
  have hb' : ∀ p, (TurnCleanup.seatAt (discarded g hand graveyard) p).board.length ≤ 40 := by
    intro p
    have hpbound := hb p
    cases p <;> cases hac : g.actor <;>
      simpa [TurnCleanup.seatAt,InteractionCleanup.seatAt,discarded,seat,OpeningRound.get,actorFin,actorIndex,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hac] using hpbound
  have hl' : ∀ p, (TurnCleanup.seatAt (discarded g hand graveyard) p).library.length ≤ 40 := by
    intro p
    have hpbound := hl p
    cases p <;> cases hac : g.actor <;>
      simpa [TurnCleanup.seatAt,InteractionCleanup.seatAt,discarded,seat,OpeningRound.get,actorFin,actorIndex,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,hac] using hpbound
  have hh' : ∀ p, (TurnCleanup.seatAt (discarded g hand graveyard) p).hand.length ≤ 40 := by
    intro p
    have hh0 := hh .One
    have hh1 := hh .Two
    have hnew : hand.length ≤ 40 := by
      change hand.val.length ≤ 40
      rw [hhandout,List.length_eraseIdx_of_lt hi]
      change (seat g).hand.val.length ≤ 40 at hhand
      omega
    cases p <;> cases hac : g.actor <;>
      simp_all [TurnCleanup.seatAt,InteractionCleanup.seatAt,discarded,seat,OpeningRound.get,actorFin,actorIndex,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
  rw [← ho]
  change WP.spec (do let after ← Game.cleanup (discarded g hand graveyard); _) _
  step with TurnCleanup.cleanup (discarded g hand graveyard) hb' ht as ⟨after,hafter⟩
  have pending : after.triggers.pending.val = [] := by
    rw [cleanup_triggers hafter]
    exact emptyTriggers
  simp only [TriggerPlacement.empty_actor_eq _ pending, bind_ok]
  split <;> simp only [bind_ok, WP.spec_ok]
  all_goals exact ⟨True.intro,hand,graveyard,hhandout,by simpa [hc] using hgrave,hafter⟩

end TurnAPI
