import ManaOrderDecisions

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderSpellTransport
open ManaObservation ManaOrder ManaOrderCleanup

/-- Replacing corresponding seats preserves every other protocol field. -/
theorem seated {g h} (e : State g h) {sa sb : Array Seat 2#usize}
    (seats : ∀ p, Seats (TwoDeck.atPlayer sa (TwoDeck.player p))
      (TwoDeck.atPlayer sb (TwoDeck.player p))) :
    State {g with seats := sa} {h with seats := sb} := by
  refine {e with life := ?_,hand := ?_,library := ?_,graveyard := ?_,boards := ?_,colors := ?_}
  all_goals intro p
  · exact (seats p).life
  · exact (seats p).hand
  · exact (seats p).library
  · exact (seats p).graveyard
  · exact (seats p).board
  · exact (seats p).colors

theorem replaced {g h} (e : State g h) (p : Player) {s t : Seat} (st : Seats s t) :
    State {g with seats := g.seats.set (OpeningTransition.actorIndex p) s}
      {h with seats := h.seats.set (OpeningTransition.actorIndex p) t} := by
  apply seated e
  intro q
  have old := seats e q
  cases p <;> cases q <;>
    simpa [TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,Array.set_val_eq,
      TurnCleanup.seatAt,InteractionCleanup.seatAt] using (by first | exact st | exact old)

theorem pair {g h} (e : State g h) {s0 s1 t0 t1 : Seat}
    (zero : Seats s0 t0) (one : Seats s1 t1) :
    State {g with seats := (g.seats.set 0#usize s0).set 1#usize s1}
      {h with seats := (h.seats.set 0#usize t0).set 1#usize t1} := by
  apply seated e
  intro p
  cases p <;> simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using
    (by first | exact zero | exact one)

theorem creature {g h a b spell} (e : State g h)
    (ha : InteractionResolver.CreatureResult g spell a)
    (hb : InteractionResolver.CreatureResult h spell b) : State a b := by
  obtain ⟨ba,na,hna,hba,rfl⟩ := ha
  obtain ⟨bb,nb,hnb,hbb,rfl⟩ := hb
  have hn : na = nb := UScalar.eq_of_val_eq (by rw [hna,hnb,e.nextId])
  have old : Seats (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller))
      (TwoDeck.atPlayer h.seats (TwoDeck.player spell.controller)) := seats e spell.controller
  have eqboard : Covers ba.val bb.val := by
    rw [hba,hbb,← e.nextId]
    constructor
    · simp only [board,List.map_append]
      exact congrArg (fun xs => xs ++ _) old.board.1
    · simp only [ManaGame.ready_append]
      exact Nat.add_le_add_right old.board.2 _
  have eqcolors : ManaColorOrder.Covers ba.val bb.val := by
    rw [hba,hbb,← e.nextId]
    exact ManaColorOrder.append old.colors _
  have es := replaced e spell.controller
    (show Seats {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board := ba}
      {TwoDeck.atPlayer h.seats (TwoDeck.player spell.controller) with board := bb} from
      {old with board := eqboard,colors := eqcolors})
  exact {es with nextId := hn}

theorem legal {g h} (e : State g h) (target : Target) :
    InteractionTargets.legal g target = InteractionTargets.legal h target := by
  cases target with
  | Player p => rfl
  | Creature id =>
    have zero := lookup_equal e .One id
    have one := lookup_equal e .Two id
    change (g.seats[0].board.val.find? (fun p => p.id == id)).map permanent =
      (h.seats[0].board.val.find? (fun p => p.id == id)).map permanent at zero
    change (g.seats[1].board.val.find? (fun p => p.id == id)).map permanent =
      (h.seats[1].board.val.find? (fun p => p.id == id)).map permanent at one
    unfold InteractionTargets.legal
    cases ga : g.seats[0].board.val.find? (fun p => p.id == id) <;>
      cases hb : h.seats[0].board.val.find? (fun p => p.id == id) <;>
      simp only [ga,hb,Option.map_none,Option.map_some,Option.some.injEq,Option.noConfusion] at zero ⊢
    all_goals try contradiction
    · cases gc : g.seats[1].board.val.find? (fun p => p.id == id) <;>
        cases hd : h.seats[1].board.val.find? (fun p => p.id == id) <;>
        simp only [gc,hd,Option.map_none,Option.map_some,Option.some.injEq,Option.noConfusion] at one ⊢
      all_goals first | contradiction | rfl | simpa [InteractionTargets.creature] using congrArg InteractionTargets.creature one
    · simpa [InteractionTargets.creature] using congrArg InteractionTargets.creature zero

/-- Board projection commutes with damage marking, including preserved tap flags. -/
theorem marked_project (id : U8) (amount : U16) (p : Permanent) :
    ManaOrderResolution.abstractPermanent (InteractionCreatureDamage.marked id amount p) =
      InteractionCreatureDamage.marked id amount (permanent p) := by
  unfold ManaOrderResolution.abstractPermanent InteractionCreatureDamage.marked permanent ManaGame.land TwoDeck.permanent
  split_ifs <;> simp_all [InteractionCreatureDamage.dealt]

theorem damaged_seat {a b m n id amount} (e : Seats a b)
    (ha : InteractionCreatureTargets.SeatEffect a m id amount)
    (hb : InteractionCreatureTargets.SeatEffect b n id amount) : Seats m n := by
  refine ⟨ha.1.trans (e.life.trans hb.1.symm),ha.2.1.trans (e.hand.trans hb.2.1.symm),
    ha.2.2.1.trans (e.library.trans hb.2.2.1.symm),
    ha.2.2.2.1.trans (e.graveyard.trans hb.2.2.2.1.symm),⟨?_,?_⟩,?_⟩
  · apply ManaOrderResolution.map_injective
    have hma := congrArg (List.map ManaOrderResolution.abstractPermanent) ha.2.2.2.2
    have hmb := congrArg (List.map ManaOrderResolution.abstractPermanent) hb.2.2.2.2
    have hs := congrArg (List.map (InteractionCreatureDamage.marked id amount)) e.board.1
    simp only [board,List.map_map,Function.comp_def] at hs ⊢
    simp only [List.map_map,Function.comp_def,ManaOrderResolution.abstract_project,marked_project] at hma hmb
    exact hma.trans (hs.trans hmb.symm)
  · have ready (s r : Seat) (effect : InteractionCreatureTargets.SeatEffect s r id amount) :
        ManaGame.ready r.board.val = ManaGame.ready s.board.val := by
      apply ManaGame.ready_flags
      have flags := congrArg (List.map fun p : TwoDeck.Permanent =>
        p.token.isNone && (p.card == 0 || p.card == 7 || p.card == 19 || p.card == 37) && !p.tapped) effect.2.2.2.2
      simp only [List.map_map,Function.comp_def,InteractionCreatureDamage.marked,TwoDeck.permanent] at flags
      exact flags
    rw [ready a m ha,ready b n hb]
    exact e.board.2
  · have sources {s t : Seat} (effect : InteractionCreatureTargets.SeatEffect s t id amount) :
        ManaColorResources.Equivalent t.board.val s.board.val := by
      apply ManaColorObservation.shape
      have shape := congrArg (List.map (fun p : TwoDeck.Permanent => (p.card,p.tapped,p.token.isNone))) effect.2.2.2.2
      simp only [List.map_map,Function.comp_def,TwoDeck.permanent,InteractionCreatureDamage.marked] at shape
      have injective : Function.Injective (fun p : cards.Card × Bool × Bool => (p.1.val,p.2)) := by
        intro x y he
        rcases x with ⟨x,xt⟩; rcases y with ⟨y,yt⟩
        have card : x = y := UScalar.eq_of_val_eq (congrArg Prod.fst he)
        have tapped := congrArg Prod.snd he
        simp_all
      apply (List.map_inj_right injective).mp
      simpa only [List.map_map,Function.comp_def] using shape
    have left := sources ha
    have right := sources hb
    constructor
    · rw [left.1,right.1]; exact e.colors.1
    · intro color; rw [left.2 color,right.2 color]; exact e.colors.2 color

theorem damage {g h a b target amount} (e : State g h)
    (ha : InteractionCreatureTargets.Effect g target amount a)
    (hb : InteractionCreatureTargets.Effect h target amount b) : State a b := by
  cases target with
  | Player p =>
    obtain ⟨la,hla,rfl⟩ := ha
    obtain ⟨lb,hlb,rfl⟩ := hb
    have old : Seats (TwoDeck.atPlayer g.seats (TwoDeck.player p))
      (TwoDeck.atPlayer h.seats (TwoDeck.player p)) := seats e p
    have life : la = lb := UScalar.eq_of_val_eq (by rw [hla,hlb,old.life])
    exact replaced e p {old with life := life}
  | Creature id =>
    simp only [InteractionCreatureTargets.Effect,← legal e (.Creature id)] at ha hb
    split at ha
    · rename_i valid
      simp only [valid,↓reduceIte] at hb
      obtain ⟨s0,s1,rfl,h0,h1⟩ := ha
      obtain ⟨t0,t1,rfl,k0,k1⟩ := hb
      exact pair e (damaged_seat (seats e .One) h0 k0) (damaged_seat (seats e .Two) h1 k1)
    · rename_i invalid
      simp only [invalid,↓reduceIte] at hb
      rw [ha,hb]
      exact e

theorem effects {g h a b targets first second} (e : State g h)
    (ha : InteractionEffects.Effects g targets first second a)
    (hb : InteractionEffects.Effects h targets first second b) : State a b := by
  cases targets with
  | None => rw [ha,hb]; exact e
  | One target => exact damage e ha hb
  | Two firstTarget secondTarget =>
    obtain ⟨ma,hma,hmb⟩ := ha
    obtain ⟨mb,hmc,hmd⟩ := hb
    exact damage (damage e hma hmc) hmb hmd

end ManaOrderSpellTransport
