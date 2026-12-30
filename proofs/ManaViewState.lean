import InteractionDecisionProjection
import ManaColorResources

open Aeneas Aeneas.Std mtg_engine
namespace ManaView
open ManaObservation

/-- Full state agreement except interchangeable basic-land tap identities.
The resource budget is retained separately by Equivalent. -/
structure Same (g h : Game) : Prop where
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
  boards : ∀ p, Equivalent (ManaGame.boardAt g p) (ManaGame.boardAt h p)

  colors : ∀ p, ManaColorResources.Equivalent (ManaGame.boardAt g p) (ManaGame.boardAt h p)

  first_step : g.first_damage_step = h.first_damage_step
  early : g.early_participants = h.early_participants
  priority_point : g.priority_point = h.priority_point
  priority : g.priority = h.priority
  mana : g.mana = h.mana
  stack : g.stack = h.stack
  triggers : g.triggers = h.triggers

theorem find_board (ps : List Permanent) (target : U8) :
    (board ps).find? (fun p => p.id == target) =
      (ps.find? (fun p => p.id == target)).map permanent := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [board,List.map_cons,List.find?_cons,ManaObservation.id]
    split <;> simp_all

theorem lookup_equal {g h} (e : Same g h) (player : Player) (target : U8) :
    ((ManaGame.boardAt g player).find? (fun p => p.id == target)).map permanent =
    ((ManaGame.boardAt h player).find? (fun p => p.id == target)).map permanent := by
  rw [← find_board,← find_board,(e.boards player).1]

theorem eligible_project (g : Game) (p : Permanent) :
    AdvancedParticipation.eligible g (permanent p) = AdvancedParticipation.eligible g p := by
  simp [AdvancedParticipation.eligible]

theorem eligible_equal {g h} (e : Same g h) (c : Combat) :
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

@[simp] theorem projected_toughness (p : Permanent) :
    PermanentToughness.effective (permanent p) = PermanentToughness.effective p := by
  unfold permanent; split <;> rfl

@[simp] theorem projected_keywords (p : Permanent) :
    PermanentKeywords.intrinsic (permanent p) = PermanentKeywords.intrinsic p := by
  unfold permanent; split <;> rfl

theorem lethal_equal {g h} (e : Same g h) (c : Combat) (source : Permanent) (j : Nat) :
    AdvancedTrample.lethalAt g c source j = AdvancedTrample.lethalAt h c source j := by
  have he := lookup_equal e (Foundation.other g.active) (c.blockers.val[j]!)
  have he' := congrArg (fun o => o.map (fun p => AdvancedKeywords.lethalAllocation
    ((PermanentKeywords.intrinsic source).deathtouch || source.temporary.grants.deathtouch)
    (PermanentToughness.effective p).toNat p.damage.val
    (c.assigned.val[j]!).val)) he
  simp only [Option.map_map,Function.comp_def,card,damage,temporary,projected_toughness] at he'
  unfold AdvancedTrample.lethalAt
  rw [← e.active]
  have result := congrArg (fun o : Option Bool => o.getD false) he'
  simp only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,AdvancedSurvivors.board] at result ⊢
  cases hg : (TwoDeck.atPlayer g.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == c.blockers.val[j]!) <;>
    cases hh : (TwoDeck.atPlayer h.seats (TwoDeck.player (Foundation.other g.active))).board.val.find? (fun p => p.id == c.blockers.val[j]!) <;>
    simpa only [hg,hh,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] using result

theorem trample_equal {g h} (e : Same g h) (source : cards.Card) :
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

theorem permitted_equal {g h} (e : Same g h) (c : Combat) :
    AdvancedTrample.permitted g c = AdvancedTrample.permitted h c := by
  have hall : ∀ source n, AdvancedTrample.allLethal g c source n = AdvancedTrample.allLethal h c source n := by
    intros; unfold AdvancedTrample.allLethal
    congr 1; funext j; exact lethal_equal e c _ j
  have he := lookup_equal e g.active c.attacker
  have he' := congrArg (fun o => o.map (fun p => ((SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).trample || AdvancedGrant.available g p.card) &&
    AdvancedTrample.allLethal g c p c.blockers.length)) he
  simp only [Option.map_map,Function.comp_def,card,temporary,all_lethal_project,projected_keywords] at he'
  unfold AdvancedTrample.permitted
  rw [← e.active]
  have result := congrArg (fun o : Option Bool => o.getD false) he'
  simp only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,AdvancedSurvivors.board,hall,trample_equal e] at result ⊢
  cases hg : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) <;>
    cases hh : (TwoDeck.atPlayer h.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) <;>
    simpa only [hg,hh,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] using result


end ManaView
