import InteractionCastComposition

open Aeneas Aeneas.Std mtg_engine
namespace InteractionTargetLegality
open InteractionTargets InteractionTargetPool InteractionActivation InteractionComposition

theorem creature_member (board : List Permanent) (id : U8)
    (h : Target.Creature id ∈ creatures board) :
    ∃ p ∈ board, p.id = id ∧ creature p = true := by
  simp only [creatures, List.mem_flatMap] at h
  obtain ⟨p, hp, member⟩ := h
  split at member
  · simp at member
  · rename_i notland
    simp only [List.mem_cons, List.not_mem_nil, or_false, Target.Creature.injEq] at member
    exact ⟨p, hp, member.symm, by cases token : p.token <;> simp_all [creature]⟩

theorem unique_global (g : Game) (fresh : InteractionIdentity.Fresh g)
    (p : Permanent) (hp : p ∈ g.seats[0].board.val ++ g.seats[1].board.val)
    (q : Permanent) (hq : q ∈ g.seats[0].board.val ++ g.seats[1].board.val)
    (same : p.id = q.id) : p = q := by
  have nodup : ((g.seats[0].board.val ++ g.seats[1].board.val).map (fun p => p.id.val)).Nodup := by
    simpa only [List.map_append, InteractionIdentity.ids] using fresh.unique
  exact List.inj_on_of_nodup_map nodup hp hq (congrArg UScalar.val same)

theorem listed (g : Game) (fresh : InteractionIdentity.Fresh g) (target : Target)
    (member : target ∈ targets g) : legal g target = true := by
  cases target with
  | Player p => rfl
  | Creature id =>
    have origin : ∃ p ∈ g.seats[0].board.val ++ g.seats[1].board.val, p.id = id ∧ creature p = true := by
      simp only [targets, List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or] at member
      rcases member with mem | mem
      · obtain ⟨p, hp, hid, hc⟩ := creature_member _ id mem
        exact ⟨p, List.mem_append_left _ hp, hid, hc⟩
      · obtain ⟨p, hp, hid, hc⟩ := creature_member _ id mem
        exact ⟨p, List.mem_append_right _ hp, hid, hc⟩
    obtain ⟨p, hp, hid, hc⟩ := origin
    cases h0 : g.seats[0].board.val.find? (fun p => p.id == id) with
    | some q =>
      have mem : q ∈ g.seats[0].board.val ++ g.seats[1].board.val := List.mem_append_left _ (List.mem_of_find?_eq_some h0)
      have same : q.id = p.id := by
        have pred := List.find?_some h0
        simpa [hid] using pred
      have eq := unique_global g fresh q mem p hp same
      simp only [legal, h0]
      simpa only [eq] using hc
    | none =>
      cases h1 : g.seats[1].board.val.find? (fun p => p.id == id) with
      | some q =>
        have mem : q ∈ g.seats[0].board.val ++ g.seats[1].board.val := List.mem_append_right _ (List.mem_of_find?_eq_some h1)
        have same : q.id = p.id := by
          have pred := List.find?_some h1
          simpa [hid] using pred
        have eq := unique_global g fresh q mem p hp same
        simp only [legal, h0, h1]
        simpa only [eq] using hc
      | none =>
        have no0 := List.find?_eq_none.mp h0
        have no1 := List.find?_eq_none.mp h1
        rcases List.mem_append.mp hp with hp | hp
        · have impossible := no0 p hp
          simp [hid] at impossible
        · have impossible := no1 p hp
          simp [hid] at impossible

@[step] theorem target_check (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (target : Target) (member : target ∈ targets g) :
    Game.target_legal g target ⦃ r => r = true ⦄ := by
  have bounds := InteractionSupportedBoards.board_bounds decks g h.conserved
  have hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40 := by
    intro i; fin_cases i
    · exact bounds .One
    · exact bounds .Two
  have hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52 := by
    intro i; fin_cases i
    · exact h.supported .One
    · exact h.supported .Two
  have hu : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q := by
    intro i; fin_cases i
    · exact InteractionIdentity.board_unique g h.identities .One
    · exact InteractionIdentity.board_unique g h.identities .Two
  apply WP.spec_mono (legal_refines g target hb hc hu)
  intro result hr
  exact hr.trans (listed g h.identities target member)

def AllLegal (g : Game) : Targets → Prop
  | .None => False
  | .One a => Game.target_legal g a = .ok true
  | .Two a b => Game.target_legal g a = .ok true ∧ Game.target_legal g b = .ok true

theorem announced (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (two : Bool) (ts : Targets) (chosen : InteractionCastSelection.Announced two (targets g) ts) :
    AllLegal g ts := by
  have check (t : Target) (mem : t ∈ targets g) : Game.target_legal g t = .ok true := by
    obtain ⟨result, he, rfl⟩ := InteractionEffects.exact_result _ _ (target_check decks g h t mem)
    exact he
  cases ts with
  | None => exact False.elim chosen
  | One a => exact check a chosen.2
  | Two a b => exact ⟨check a chosen.2.1, check b chosen.2.2.1⟩

@[step] theorem cast (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (i : Usize) (pay : interaction.ManaPool) (ts : Targets)
    (member : Action.CastTargeted i pay ts ∈ actions.val) :
    Game.apply g g.actor (.CastTargeted i pay ts) ⦃ r =>
      r.1 = .Ok () ∧ Domain decks r.2 ∧ AllLegal g ts ⦄ := by
  have offered := InteractionCastSelection.legal_spell decks g h live priority actions menu (.CastTargeted i pay ts) trivial member
  obtain ⟨hi, eligible, payable, two, selected⟩ := InteractionCastSelection.targeted _ _ _ _ _ i pay ts offered
  have valid := announced decks g h two ts selected
  apply WP.spec_mono (InteractionCastComposition.targeted decks g h live priority actions menu i pay ts member)
  intro r hr
  exact ⟨hr.1, hr.2, valid⟩

end InteractionTargetLegality
