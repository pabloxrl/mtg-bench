import SpellProgramState
import SpellResultState

open Aeneas Aeneas.Std mtg_engine
namespace SpellProgramStructural

def closed (g : Game) : Game := {g with actor := g.active}

theorem active {decks g} (h : DeploymentInvariant.Inv decks g) : g.priority.active = g.active := by
  have same := h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change TwoDeck.player g.priority.active = TwoDeck.player g.active at same
  cases a : g.priority.active <;> cases b : g.active <;> simp_all [TwoDeck.player]

theorem alive {decks g rest r controller failed} (h : DeploymentInvariant.Inv decks g)
    (live : g.outcome = none) (d : SpellProgramState.Data (InteractionStack.popped g rest) r controller failed) :
    ∀ p : TwoDeck.Player, 0 < ((TwoDeck.abstract r).seats p).life := by
  have original := h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [TwoDeck.abstract,live,Option.map_none] at original
  intro p
  cases p
  · have eq := congrArg UScalar.val (d.life_player .One)
    change r.seats.val[0].life.val = g.seats.val[0].life.val at eq
    change 0 < r.seats.val[0].life.val
    rw [eq]
    exact original .one
  · have eq := congrArg UScalar.val (d.life_player .Two)
    change r.seats.val[1].life.val = g.seats.val[1].life.val at eq
    change 0 < r.seats.val[1].life.val
    rw [eq]
    exact original .two

theorem abstract_closed {decks g rest spell r controller failed} (h : DeploymentInvariant.Inv decks g)
    (live : g.outcome = none) (stack : g.stack.val = rest.val ++ [spell])
    (d : SpellProgramState.Data (InteractionStack.popped g rest) r controller failed) :
    TwoDeck.abstract (closed r) = InteractionDamageState.resolved (TwoDeck.abstract g)
      (TwoDeck.abstract r).seats (TwoDeck.abstract r).combat
      (rest.val.map (fun spell => (spell.card.val,TwoDeck.player spell.controller))) := by
  have health := alive h live d
  have outcome : InteractionDamageState.outcome (TwoDeck.abstract r).seats = none := by
    simp [InteractionDamageState.outcome,Nat.ne_of_gt (health .one),Nat.ne_of_gt (health .two)]
  unfold InteractionDamageState.resolved
  rw [outcome,d.frame]
  simp [closed,TwoDeck.abstract,InteractionStack.popped,stack,active h,live]

theorem ids {g after r spell program first second failed}
    (domain : SpellNoAllocation.Program program)
    (effect : SpellProgram.Executed g after spell program first second failed)
    (post : SpellPost.Post after spell r) :
    (TwoDeck.boardIds (TwoDeck.abstract r)).Sublist (TwoDeck.boardIds (TwoDeck.abstract g)) := by
  have e := SpellObjects.executed g after spell program first second failed domain effect
  have p := SpellObjects.post after r spell post
  have sub := (((p 0).trans (e 0)).append ((p 1).trans (e 1))).map Prod.fst
  simpa [TwoDeck.boardIds,TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer,TwoDeck.permanent,
    SpellObjects.key,List.map_append,List.map_map,Function.comp_def] using sub

theorem entries {decks g rest r controller failed} (h : DeploymentInvariant.Inv decks g)
    (d : SpellProgramState.Data (InteractionStack.popped g rest) r controller failed) :
    (∀ c ∈ (TwoDeck.abstract r).combat, CombatState.Entry (TwoDeck.abstract r) c) ∧
    ((TwoDeck.abstract r).combat.map TwoDeck.Combat.attacker).Nodup ∧
    ((TwoDeck.abstract r).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
  apply AdvancedPrunedEntries.retained_preserving h ?_ ?_ ?_ d.combat
  · intro player q hq
    obtain ⟨p,hp,attrs,damage⟩ := d.origin_player player q hq
    exact ⟨p,hp,attrs⟩
  · rw [d.frame]; rfl
  · intro phase; rw [d.frame] at phase; exact phase

/-- The selected program's post-state satisfies all structural rules before
    assigning its possible deck-out result. -/
theorem valid {decks g rest spell after r program first second failed}
    (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (stack : g.stack.val = rest.val ++ [spell]) (hc : spell.card.val < 52)
    (ability : (Mana.facts spell.card).ability = .Spell program)
    (effect : SpellProgram.Executed (InteractionStack.popped g rest) after spell program first second failed)
    (post : SpellPost.Post after spell r)
    (conserved : InteractionInventory.Conserved (fun p => decks (TwoDeck.player p)) r) :
    TwoDeck.Valid decks (TwoDeck.abstract (closed r)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,supported,_,noCombat,_⟩ := h.valid
  have d := SpellProgramState.data _ after r spell program first second failed hc ability effect post
  have groups := entries h d
  have board := ids (SpellNoAllocation.ordinary spell.card hc program ability) effect post
  have ha : r.active = g.active := by rw [d.frame]; rfl
  have hp : r.phase = g.phase := by rw [d.frame]; rfl
  have remaining : r.stack = rest := by rw [d.frame]; rfl
  rw [abstract_closed h live stack d]
  apply InteractionDamageState.valid h.valid ?_ ?_ _ _ _ ?_ ?_ ?_ ?_ groups.2.1 groups.2.2 ?_
  · cases p : g.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase]
  · cases p : g.phase <;> cases w : g.priority_point <;>
      simpa [TwoDeck.abstract,TwoDeck.phase,InteractionInvariant.HasPriority,p,w] using priority
  · simpa only [TwoDeck.abstract,remaining] using SpellProgramState.seats h d conserved
  · simpa only [InteractionDamageState.resolved,TwoDeck.boardIds,TwoDeck.abstract,InteractionStack.popped] using board
  · intro object member
    apply supported object
    simpa [TwoDeck.abstract,stack] using List.mem_append_left [(spell.card.val,TwoDeck.player spell.controller)] member
  · intro main
    have old := noCombat main
    have empty : g.combat.val = [] := List.map_eq_nil_iff.mp old
    change r.combat.val.map TwoDeck.combat = []
    rw [d.combat]
    change AdvancedSurvivors.entries r g.combat.val = []
    rw [empty]
    rfl
  · intro c member
    simpa only [CombatState.Entry,InteractionDamageState.resolved,TwoDeck.abstract,ha,hp] using groups.1 c member

end SpellProgramStructural
