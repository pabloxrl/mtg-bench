import ManaTransport
import ManaColorOrder

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrder
open ManaObservation ManaGame

/-- Wasting mana can remove future casts. The correct reverse simulation uses
budget inclusion, not equality of menus or erased public observations. -/
def Covers (a b : List Permanent) : Prop := board a = board b ∧ ready a ≤ ready b

theorem of_equivalent {a b} (h : Equivalent a b) : Covers a b := ⟨h.1,Nat.le_of_eq h.2⟩

theorem mono_color {a b} (h : Covers a b) (c : cards.Color)
    (ha : ManaChoices.Monocolor a c) : ManaChoices.Monocolor b c := by
  apply (monocolor_board b c).mp
  rw [← h.1]
  exact (monocolor_board a c).mpr ha

theorem affordable {a b} (h : Covers a b) (c : cards.Card)
    (hm : ManaChoices.Monocolor a (Mana.facts c).color)
    (hp : Mana.Payable a c) : Mana.Payable b c := by
  rw [payable_budget b c (mono_color h _ hm)]
  exact Nat.le_trans ((payable_budget a c hm).mp hp) h.2

theorem combat {a b} (h : Covers a b) (ab : List Permanent) (cs : List Combat) :
    CombatMenus.attacks cs a = CombatMenus.attacks cs b ∧
      CombatMenus.blocks ab cs a = CombatMenus.blocks ab cs b := by
  rw [← (combat_menus a ab cs).1,← (combat_menus b ab cs).1,
    ← (combat_menus a ab cs).2,← (combat_menus b ab cs).2,h.1]
  exact ⟨rfl,rfl⟩

theorem power {a b} (h : Covers a b) (id : U8) :
    ManaObservation.power a id = ManaObservation.power b id := by
  rw [← power_board a,← power_board b,h.1]

theorem paid {a b : List Permanent} {xs ys : List Nat} (h : Covers a b)
    (hx : xs.Nodup) (hy : ys.Nodup) (hlen : xs.length = ys.length)
    (hex : ∀ i ∈ xs, i < a.length ∧ Mana.availableAt a i = true)
    (hey : ∀ i ∈ ys, i < b.length ∧ Mana.availableAt b i = true) :
    Covers (Deployment.tapped a xs) (Deployment.tapped b ys) := by
  constructor
  · rw [tapped_board a xs hex,tapped_board b ys hey,h.1]
  · rw [ready_tapped a xs hx hex,ready_tapped b ys hy hey,hlen]
    exact Nat.sub_le_sub_right h.2 _

/-- Extra activations that are subsequently wasted may consume more lands than
canonical payment, but cannot enable a continuation unavailable canonically. -/
theorem spent {a b : List Permanent} {xs ys : List Nat} (h : Covers a b)
    (hx : xs.Nodup) (hy : ys.Nodup) (hlen : ys.length ≤ xs.length)
    (hex : ∀ i ∈ xs, i < a.length ∧ Mana.availableAt a i = true)
    (hey : ∀ i ∈ ys, i < b.length ∧ Mana.availableAt b i = true) :
    Covers (Deployment.tapped a xs) (Deployment.tapped b ys) := by
  constructor
  · rw [tapped_board a xs hex,tapped_board b ys hey,h.1]
  · rw [ready_tapped a xs hx hex,ready_tapped b ys hy hey]
    have hready := h.2
    omega

theorem append {a b} (h : Covers a b) (p : Permanent) : Covers (a ++ [p]) (b ++ [p]) := by
  constructor
  · simp only [board,List.map_append]
    exact congrArg (· ++ board [p]) h.1
  · rw [ready_append,ready_append]; exact Nat.add_le_add_right h.2 _

theorem survivors {a b} (h : Covers a b) (dt : Array Bool 240#usize) :
    Covers (AdvancedDeaths.survivors dt a) (AdvancedDeaths.survivors dt b) ∧
      AdvancedDeaths.deaths dt a = AdvancedDeaths.deaths dt b := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [survivors_board,survivors_board,h.1]
  · rw [ready_survivors,ready_survivors]; exact h.2
  · rw [← deaths_board a dt,← deaths_board b dt,h.1]

theorem clear {a b} (h : Covers a b) :
    Covers (a.map TurnSeats.cleared) (b.map TurnSeats.cleared) := by
  constructor
  · have he := congrArg (List.map TurnSeats.cleared) h.1
    simp only [board,List.map_map,Function.comp_def,clear_permanent]
    simpa only [board,List.map_map,Function.comp_def] using he
  · rw [ready_cleared,ready_cleared]; exact h.2

/-- Untap removes any difference caused by earlier waste. -/
theorem untap {a b} (h : Covers a b) :
    Equivalent (a.map TurnSeats.ready) (b.map TurnSeats.ready) := by
  constructor
  · have he := congrArg (List.map TurnSeats.ready) h.1
    simp only [board,List.map_map,Function.comp_def,untap_permanent]
    simpa only [board,List.map_map,Function.comp_def] using he
  · rw [ready_untapped,ready_untapped,← land_count a,← land_count b,h.1]

structure State (g h : Game) : Prop where
  actor : g.actor = h.actor
  active : g.active = h.active
  turn : g.turn = h.turn
  phase : g.phase = h.phase
  rng : g.rng = h.rng
  nextId : g.next_id = h.next_id
  land : g.land_played = h.land_played
  combat : g.combat = h.combat
  kept : g.kept = h.kept
  declarations : g.declarations = h.declarations
  mulligans : g.mulligans = h.mulligans
  bottom : g.bottom = h.bottom
  outcome : g.outcome = h.outcome
  life : ∀ p, (TurnCleanup.seatAt g p).life = (TurnCleanup.seatAt h p).life
  hand : ∀ p, (TurnCleanup.seatAt g p).hand = (TurnCleanup.seatAt h p).hand
  library : ∀ p, (TurnCleanup.seatAt g p).library = (TurnCleanup.seatAt h p).library
  graveyard : ∀ p, (TurnCleanup.seatAt g p).graveyard = (TurnCleanup.seatAt h p).graveyard
  boards : ∀ p, Covers (ManaGame.boardAt g p) (ManaGame.boardAt h p)

  colors : ∀ p, ManaColorOrder.Covers (ManaGame.boardAt g p) (ManaGame.boardAt h p)

  first_step : g.first_damage_step = h.first_damage_step
  early : g.early_participants = h.early_participants
  priority_point : g.priority_point = h.priority_point
  priority : g.priority = h.priority
  mana : g.mana = h.mana
  stack : g.stack = h.stack
  triggers : g.triggers = h.triggers

theorem lookup_equal {g h} (e : State g h) (player : Player) (target : U8) :
    ((ManaGame.boardAt g player).find? (fun p => p.id == target)).map permanent =
    ((ManaGame.boardAt h player).find? (fun p => p.id == target)).map permanent := by
  rw [← ManaView.find_board,← ManaView.find_board,(e.boards player).1]

theorem eligible_project (g : Game) (p : Permanent) :
    AdvancedParticipation.eligible g (permanent p) = AdvancedParticipation.eligible g p := by
  simp [AdvancedParticipation.eligible]

theorem eligible_equal {g h} (e : State g h) (c : Combat) :
    (∃ p ∈ ManaGame.boardAt g g.active, p.id = c.attacker ∧ AdvancedParticipation.eligible g p = true) ↔
    (∃ p ∈ ManaGame.boardAt h h.active, p.id = c.attacker ∧ AdvancedParticipation.eligible h p = true) := by
  have project (ps : List Permanent) (game : Game) :
      (∃ p ∈ board ps, p.id = c.attacker ∧ AdvancedParticipation.eligible game p = true) ↔
      (∃ p ∈ ps, p.id = c.attacker ∧ AdvancedParticipation.eligible game p = true) := by
    simp only [board,List.mem_map,exists_exists_and_eq_and,ManaObservation.id,eligible_project]
  rw [← project (ManaGame.boardAt g g.active) g,← project (ManaGame.boardAt h h.active) h,← e.active,(e.boards g.active).1]
  simp only [AdvancedParticipation.eligible,e.first_step,e.early]

theorem option_default (o : Option Permanent) (f : Permanent → Bool) :
    (o.map f).getD false = (match o with | none => false | some p => f p) := by
  cases o <;> rfl

theorem lethal_equal {g h} (e : State g h) (c : Combat) (source : Permanent) (j : Nat) :
    AdvancedTrample.lethalAt g c source j = AdvancedTrample.lethalAt h c source j := by
  have he := lookup_equal e (Foundation.other g.active) (c.blockers.val[j]!)
  have he' := congrArg (fun o => o.map (fun p => AdvancedKeywords.lethalAllocation
    ((PermanentKeywords.intrinsic source).deathtouch || source.temporary.grants.deathtouch)
    (PermanentToughness.effective p).toNat p.damage.val
    (c.assigned.val[j]!).val)) he
  simp only [Option.map_map,Function.comp_def,card,damage,temporary,ManaView.projected_toughness] at he'
  unfold AdvancedTrample.lethalAt
  rw [← e.active]
  have result := congrArg (fun o : Option Bool => o.getD false) he'
  simp only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,AdvancedSurvivors.board] at result ⊢
  cases hg : (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == c.blockers.val[j]!) <;>
    cases hh : (TwoDeck.atPlayer h.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == c.blockers.val[j]!) <;>
    simpa only [hg,hh,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] using result

theorem trample_equal {g h} (e : State g h) (source : cards.Card) :
    AdvancedGrant.available g source = AdvancedGrant.available h source := by
  have hb := congrArg (fun ps : List Permanent => ps.any (fun p => p.token.isNone && p.card.val == 0)) (e.boards g.active).1
  simp only [board,List.any_map,Function.comp_def,card,token] at hb
  have hg := e.graveyard g.active
  unfold AdvancedGrant.available
  rw [← e.active]
  change (_ || ((TurnCleanup.seatAt g g.active).graveyard.val.any _ && (ManaGame.boardAt g g.active).any _)) =
    (_ || ((TurnCleanup.seatAt h g.active).graveyard.val.any _ && (ManaGame.boardAt h g.active).any _))
  rw [hg,hb]

@[simp] theorem lethal_project (g : Game) (c : Combat) (source : Permanent) (j : Nat) :
    AdvancedTrample.lethalAt g c (permanent source) j = AdvancedTrample.lethalAt g c source j := by
  simp [AdvancedTrample.lethalAt]

@[simp] theorem all_lethal_project (g : Game) (c : Combat) (source : Permanent) (n : Nat) :
    AdvancedTrample.allLethal g c (permanent source) n = AdvancedTrample.allLethal g c source n := by
  unfold AdvancedTrample.allLethal
  congr 1
  funext j
  exact lethal_project g c source j

theorem permitted_equal {g h} (e : State g h) (c : Combat) :
    AdvancedTrample.permitted g c = AdvancedTrample.permitted h c := by
  have hall : ∀ source n, AdvancedTrample.allLethal g c source n = AdvancedTrample.allLethal h c source n := by
    intros; unfold AdvancedTrample.allLethal
    congr 1; funext j; exact lethal_equal e c _ j
  have he := lookup_equal e g.active c.attacker
  have he' := congrArg (fun o => o.map (fun p => ((SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).trample || AdvancedGrant.available g p.card) &&
    AdvancedTrample.allLethal g c p c.blockers.length)) he
  simp only [Option.map_map,Function.comp_def,card,temporary,all_lethal_project,ManaView.projected_keywords] at he'
  unfold AdvancedTrample.permitted
  rw [← e.active]
  have result := congrArg (fun o : Option Bool => o.getD false) he'
  simp only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,AdvancedSurvivors.board,hall,trample_equal e] at result ⊢
  cases hg : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) <;>
    cases hh : (TwoDeck.atPlayer h.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) <;>
    simpa only [hg,hh,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] using result


end ManaOrder
