import generated.MtgEngine
open Aeneas Aeneas.Std mtg_engine
namespace TokenCharacteristics

def color : tokens.Definition → cards.Color
  | .Soldier | .Spirit => .White
  | .Goblin => .Red

/-- Token definitions supply characteristics independently of the creating card.
Even an invalid origin lookup is unreachable in these extracted branches. -/
theorem printed (p : Permanent) (definition : tokens.Definition)
    (token : p.token = some definition) :
    Permanent.printed_power p = .ok 1#u16 ∧
    Permanent.printed_toughness p = .ok 1#u16 ∧
    Permanent.color p = .ok (color definition) ∧
    Permanent.is_land p = .ok false := by
  cases definition <;> simp [Permanent.printed_power, Permanent.printed_toughness,
    Permanent.color, Permanent.is_land, token, tokens.Definition.power,
    tokens.Definition.toughness, tokens.Definition.color, color,
    core.option.Option.is_none, core.option.Option.is_some]

/-- The creating card's death trigger, activated abilities and prevention are
not copied to a token. This rules out the Doomed Traveler origin-recursion bug. -/
theorem no_inherited_ability (p : Permanent) (definition : tokens.Definition)
    (token : p.token = some definition) (amount : U16) :
    Permanent.intrinsic_ability p = .ok .Vanilla ∧
    Permanent.damage_after_prevention p amount = .ok amount := by
  simp [Permanent.intrinsic_ability, Permanent.damage_after_prevention, token,
    core.option.Option.is_some]

/-- Temporary grants still combine with the token's own intrinsic keyword set. -/
theorem keywords (p : Permanent) (definition : tokens.Definition)
    (token : p.token = some definition) :
    Permanent.keywords p = (do
      let intrinsic ← tokens.Definition.keywords definition
      spells.union intrinsic p.temporary.grants) := by
  simp [Permanent.keywords, token]

#print axioms printed
#print axioms no_inherited_ability
#print axioms keywords
end TokenCharacteristics
