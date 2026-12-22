import InterfaceClone

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceReplay

/-- Replay is a fold of the extracted public API, retaining typed rejections.
    Caller/player pairs are explicit; no policy reads a cloned Game here. -/
def replay (g : Game) : List (Player × Action) → Result Game
  | [] => .ok g
  | (p,a)::xs => do
    let (_,r) ← Game.apply g p a
    replay r xs

theorem append (g : Game) (xs ys : List (Player × Action)) :
    replay g (xs ++ ys) = (do let r ← replay g xs; replay r ys) := by
  induction xs generalizing g with
  | nil => simp [replay]
  | cons x xs ih =>
    simp only [List.cons_append,replay,ih]
    exact (Std.bind_assoc (Game.apply g x.1 x.2) (fun r => replay r.2 xs) (fun r => replay r ys)).symm

/-- Identical decks, seed and typed history run the same extracted constructor
    and transitions. Equality includes exact RNG and all ordered zones. -/
theorem seeded (seed seed' : U64) (decks decks' : Array cards.Deck 2#usize)
    (xs ys : List (Player × Action)) (hs : seed = seed') (hd : decks = decks') (hx : xs = ys) :
    (do let g ← Game.new seed decks; replay g xs) =
      (do let g ← Game.new seed' decks'; replay g ys) := by
  subst seed' decks' ys
  rfl

/-- In the ownership translation the only mutable output is the branch result.
    Both retained copies are the original complete value, for every history;
    failure/divergence is preserved, rather than assumed away. Totality for
    legal histories is supplied by the interface transition theorem. -/
theorem isolated (g : Game) (xs : List (Player × Action)) :
    (do
      let original ← Game.Insts.CoreCloneClone.clone g
      let sibling ← Game.Insts.CoreCloneClone.clone g
      let branch ← Game.Insts.CoreCloneClone.clone g
      let changed ← replay branch xs
      .ok (original,sibling,changed)) =
    (do let changed ← replay g xs; .ok (g,g,changed)) := by
  simp [InterfaceClone.game]
  rfl


end InterfaceReplay
