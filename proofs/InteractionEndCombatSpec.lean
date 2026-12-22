import AdvancedAllocationComplete

open Aeneas Aeneas.Std mtg_engine
namespace InteractionEndCombat

def ended (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with
    actor := g.active, priority_point := some .EndCombat,
    priority := ⟨g.active,g.active,false⟩, mana := Array.repeat 2#usize pool}

def finished (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with
    actor := g.active, phase := .Main2, priority_point := none,
    priority := ⟨g.active,g.active,false⟩, mana := Array.repeat 2#usize pool,
    combat := alloc.vec.Vec.new Combat, first_damage_step := false,
    early_participants := alloc.vec.Vec.new U8}

end InteractionEndCombat
namespace InteractionResumeCombat
def closed (g : Game) : Game := {g with priority_point := none}

end InteractionResumeCombat
