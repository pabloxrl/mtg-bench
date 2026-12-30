import SpellCharacteristics
import InteractionTargets
import OpeningActions

open Aeneas Aeneas.Std mtg_engine
namespace SpellTargets
noncomputable section

/-- Catalog interpretation includes every registered definition, including Island. -/
def baseKeywords (ability : registry.Ability) : keywords.Keywords :=
  match ability with
  | .Keywords value | .GraveyardTrample value | .PreventDamage _ value => value
  | _ => keywords.Keywords.NONE

def land (kind : registry.CardType) : Bool :=
  match kind with | .BasicLand => true | _ => false

theorem keywords_refines (c : cards.Card) (hc : c.val < 52) :
    cards.Card.keywords c = .ok (baseKeywords (Mana.facts c).ability) := by
  simp only [cards.Card.keywords,Mana.catalog_facts_refines c hc,bind_ok]
  cases (Mana.facts c).ability <;> rfl

theorem land_refines (c : cards.Card) (hc : c.val < 52) :
    cards.Card.is_land c = .ok (land (Mana.facts c).card_type) := by
  simp only [cards.Card.is_land,Mana.catalog_facts_refines c hc,bind_ok]
  cases (Mana.facts c).card_type <;> rfl

def permanentLand (p : Permanent) : Bool :=
  p.token.isNone && land (Mana.facts p.card).card_type

def permanentColor (p : Permanent) : cards.Color :=
  match p.token with
  | none => (Mana.facts p.card).color
  | some .Soldier | some .Spirit => .White
  | some .Goblin => .Red

def intrinsicKeywords (p : Permanent) : keywords.Keywords :=
  match p.token with
  | none => baseKeywords (Mana.facts p.card).ability
  | some .Spirit => { keywords.Keywords.NONE with flying := true }
  | some _ => keywords.Keywords.NONE

theorem permanent_land (p : Permanent) (hc : p.card.val < 52) :
    Permanent.is_land p = .ok (permanentLand p) := by
  cases ht : p.token <;> simp [Permanent.is_land, ht, permanentLand,
    land_refines p.card hc, core.option.Option.is_none]

theorem permanent_color (p : Permanent) (hc : p.card.val < 52) :
    Permanent.color p = .ok (permanentColor p) := by
  cases ht : p.token with
  | none => simp [Permanent.color, ht, permanentColor, Mana.catalog_facts_refines p.card hc]
  | some definition => cases definition <;> simp [Permanent.color, ht, permanentColor, tokens.Definition.color]

theorem permanent_keywords (p : Permanent) (hc : p.card.val < 52) :
    Permanent.keywords p = .ok (SpellCharacteristics.grants (intrinsicKeywords p) p.temporary.grants) := by
  cases ht : p.token with
  | none => simp [Permanent.keywords, ht, intrinsicKeywords, keywords_refines p.card hc,
      SpellCharacteristics.union_refines]
  | some definition => cases definition <;> simp [Permanent.keywords, ht, intrinsicKeywords,
      tokens.Definition.keywords, SpellCharacteristics.union_refines]

def allowed (filter : spells.TargetFilter) (p : Permanent) : Bool :=
  !permanentLand p &&
    SpellCharacteristics.creatureAllowed filter (permanentColor p) p.tapped
      (SpellCharacteristics.grants (intrinsicKeywords p) p.temporary.grants)

def found (g : Game) (id : U8) : Option Permanent :=
  (g.seats[0].board.val.find? (fun p => p.id == id)).orElse
    (fun _ => g.seats[1].board.val.find? (fun p => p.id == id))

def legal (g : Game) (filter : spells.TargetFilter) : Target → Bool
  | .Player _ => match filter with | .AnyTarget => true | .Creature _ => false
  | .Creature id => (found g id).any (allowed filter)

structure Ready (g : Game) : Prop where
  bound : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40
  cards : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52
  unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
    ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q

@[step] theorem filtered_refines (g : Game) (filter : spells.TargetFilter) (target : Target)
    (h : Ready g) :
    spells.Game.filtered_target g filter target ⦃ r => r = legal g filter target ⦄ := by
  cases target with
  | Player p => cases filter <;> simp [spells.Game.filtered_target,legal]
  | Creature id =>
    unfold spells.Game.filtered_target
    step with CombatLookup.permanent_total g .One id (h.bound 0) (h.unique 0) as ⟨a,ha⟩
    simp only [TwoDeck.atPlayer,TwoDeck.player] at ha
    subst a
    cases h0 : g.seats[0].board.val.find? (fun p => p.id == id) with
    | some p =>
      simp only [h0,bind_ok]
      have h0' : g.seats.val[0].board.val.find? (fun p => p.id == id) = some p := h0
      have hc := h.cards 0 p (List.mem_of_find?_eq_some h0)
      rw [permanent_land p hc]
      simp only [bind_ok]
      split_ifs with hl
      · simp [legal,found,h0',allowed,hl]
      · rw [permanent_color p hc]
        simp only [bind_ok]
        rw [permanent_keywords p hc]
        simp [SpellCharacteristics.creature_filter_refines,legal,found,h0',allowed,hl]
    | none =>
      simp only [h0]
      step with CombatLookup.permanent_total g .Two id (h.bound 1) (h.unique 1) as ⟨b,hb⟩
      simp only [TwoDeck.atPlayer,TwoDeck.player] at hb
      subst b
      have h0' : g.seats.val[0].board.val.find? (fun p => p.id == id) = none := h0
      cases h1 : g.seats[1].board.val.find? (fun p => p.id == id) with
      | none =>
        have h1' : g.seats.val[1].board.val.find? (fun p => p.id == id) = none := h1
        simp [legal,found,h0',h1']
      | some p =>
        simp only [h1,bind_ok]
        have h1' : g.seats.val[1].board.val.find? (fun p => p.id == id) = some p := h1
        have hc := h.cards 1 p (List.mem_of_find?_eq_some h1)
        rw [permanent_land p hc]
        simp only [bind_ok]
        split_ifs with hl
        · simp [legal,found,h0',h1',allowed,hl]
        · rw [permanent_color p hc]
          simp only [bind_ok]
          rw [permanent_keywords p hc]
          simp [SpellCharacteristics.creature_filter_refines,legal,found,h0',h1',allowed,hl]

def filterFor (choices : spells.TargetChoices) (slot : spells.TargetSlot) : Option spells.TargetFilter :=
  match choices, slot with
  | .None, _ | .One _, .Second => none
  | .One f, .First | .TwoDistinct f _, .First | .TwoDistinct _ f, .Second => some f

@[simp] theorem filter_refines (program : spells.Program) (slot : spells.TargetSlot) :
    spells.Program.filter program slot = .ok (filterFor program.targets slot) := by
  cases hf : program.targets <;> cases slot <;> simp [spells.Program.filter,hf,filterFor]

def slotLegal (g : Game) (program : spells.Program) (targets : Targets) (slot : spells.TargetSlot) : Bool :=
  match filterFor program.targets slot, SpellCharacteristics.selectedTarget slot targets with
  | some filter, some target => legal g filter target
  | _, _ => false

@[step] theorem slot_refines (g : Game) (program : spells.Program) (targets : Targets)
    (slot : spells.TargetSlot) (h : Ready g) :
    spells.Game.slot_legal g program targets slot ⦃ r => r = slotLegal g program targets slot ⦄ := by
  simp only [spells.Game.slot_legal,filter_refines,SpellCharacteristics.target_slot_refines,bind_ok]
  cases hf : filterFor program.targets slot with
  | none => simp [slotLegal,hf]
  | some filter =>
    cases ht : SpellCharacteristics.selectedTarget slot targets with
    | none => simp [slotLegal,hf,ht]
    | some target => simpa [slotLegal,hf,ht] using filtered_refines g filter target h


@[simp] theorem target_ne (a b : Target) :
    core.cmp.PartialEq.ne.trait_default Target.Insts.CoreCmpPartialEqTarget a b =
      .ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,OpeningActions.target_eq]

/-- Casting requires the declared arity and distinct targets, with every filter satisfied. -/
def choicesLegal (g : Game) (choices : spells.TargetChoices) (targets : Targets) : Bool :=
  match choices, targets with
  | .None, .None => true
  | .One f, .One t => legal g f t
  | .TwoDistinct a b, .Two x y => decide (x ≠ y) && legal g a x && legal g b y
  | _, _ => false

@[step] theorem choices_refines (g : Game) (program : spells.Program) (targets : Targets)
    (h : Ready g) :
    spells.Game.program_targets_legal g program targets ⦃ r => r = choicesLegal g program.targets targets ⦄ := by
  unfold spells.Game.program_targets_legal
  cases hc : program.targets <;> cases targets <;>
    simp only [choicesLegal,WP.spec_ok]
  all_goals try rfl
  · exact filtered_refines _ _ _ h
  · simp only [target_ne,bind_ok]
    split_ifs with distinct
    · step with filtered_refines _ _ _ h as ⟨first,hfirst⟩
      subst first
      split_ifs with valid
      · step with filtered_refines _ _ _ h as ⟨second,hsecond⟩
        simp_all
      · simp_all
    · simp_all

/-- The legacy damage operation's target check agrees with the general filter
    across the full catalog, rather than assuming the old land-ID prefix. -/
@[step] theorem damage_target_refines (g : Game) (target : Target) (h : Ready g) :
    Game.target_legal g target ⦃ r => r = legal g .AnyTarget target ⦄ := by
  cases target with
  | Player p => simp [Game.target_legal,legal]
  | Creature id =>
    unfold Game.target_legal
    step with CombatLookup.permanent_total g .One id (h.bound 0) (h.unique 0) as ⟨a,ha⟩
    simp only [TwoDeck.atPlayer,TwoDeck.player] at ha
    subst a
    cases h0 : g.seats[0].board.val.find? (fun p => p.id == id) with
    | some p =>
      have hc := h.cards 0 p (List.mem_of_find?_eq_some h0)
      have h0' : g.seats.val[0].board.val.find? (fun p => p.id == id) = some p := h0
      simp [permanent_land p hc,legal,found,h0',allowed,SpellCharacteristics.creatureAllowed]
    | none =>
      step with CombatLookup.permanent_total g .Two id (h.bound 1) (h.unique 1) as ⟨b,hb⟩
      simp only [TwoDeck.atPlayer,TwoDeck.player] at hb
      subst b
      have h0' : g.seats.val[0].board.val.find? (fun p => p.id == id) = none := h0
      cases h1 : g.seats[1].board.val.find? (fun p => p.id == id) with
      | none =>
        have h1' : g.seats.val[1].board.val.find? (fun p => p.id == id) = none := h1
        simp [legal,found,h0',h1']
      | some p =>
        have hc := h.cards 1 p (List.mem_of_find?_eq_some h1)
        have h1' : g.seats.val[1].board.val.find? (fun p => p.id == id) = some p := h1
        simp [permanent_land p hc,legal,found,h0',h1',allowed,SpellCharacteristics.creatureAllowed]

/-- A departed object fails every filter at resolution. -/
theorem departed (g : Game) (filter : spells.TargetFilter) (id : U8)
    (absent : found g id = none) : legal g filter (.Creature id) = false := by
  simp [legal,absent]

#print axioms choices_refines
#print axioms damage_target_refines

#print axioms filtered_refines
#print axioms slot_refines
end
end SpellTargets
