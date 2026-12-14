import ManaOrderBoundary

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderResolution
open ManaObservation ManaOrder ManaOrderCleanup

/-- The same land projection on the independent natural-valued state vocabulary. -/
def abstractPermanent (p : TwoDeck.Permanent) : TwoDeck.Permanent :=
  if p.card == 0 || p.card == 7 || p.card == 19 then {p with tapped := false} else p

theorem abstract_project (p : Permanent) :
    abstractPermanent (TwoDeck.permanent p) = TwoDeck.permanent (permanent p) := by
  unfold abstractPermanent permanent ManaGame.land TwoDeck.permanent
  split <;> rfl

theorem marked_project (damage : Array U16 80#usize) (p : Permanent) :
    abstractPermanent (CombatMark.marked damage p) = CombatMark.marked damage (permanent p) := by
  unfold abstractPermanent CombatMark.marked permanent ManaGame.land TwoDeck.permanent
  split <;> rfl

theorem map_injective {a b : List Permanent}
    (h : a.map TwoDeck.permanent = b.map TwoDeck.permanent) : a = b := by
  induction a generalizing b with
  | nil => simpa using h
  | cons p ps ih =>
    cases b with
    | nil => simp at h
    | cons q qs =>
      have he := List.cons.inj h
      rw [CombatMark.permanent_injective he.1,ih he.2]

theorem marked {a b m n damage} (e : Seats a b)
    (ha : CombatResolution.Marked a m damage) (hb : CombatResolution.Marked b n damage) : Seats m n := by
  refine ⟨ha.life.trans (e.life.trans hb.life.symm),ha.hand.trans (e.hand.trans hb.hand.symm),
    ha.library.trans (e.library.trans hb.library.symm),ha.graveyard.trans (e.graveyard.trans hb.graveyard.symm),?_,?_⟩
  · apply map_injective
    have hma := congrArg (List.map abstractPermanent) ha.board
    have hmb := congrArg (List.map abstractPermanent) hb.board
    have hs := congrArg (List.map (CombatMark.marked damage)) e.board.1
    simp only [board,List.map_map,Function.comp_def] at hs ⊢
    simp only [List.map_map,Function.comp_def,abstract_project,marked_project] at hma hmb
    exact hma.trans (hs.trans hmb.symm)
  · have hm := (ManaGame.marked ha).2
    have hn := (ManaGame.marked hb).2
    rw [hm,hn]
    exact e.board.2

theorem killed {a b m n} (e : Seats a b)
    (ha : CombatResolution.Killed a m) (hb : CombatResolution.Killed b n) : Seats m n := by
  refine ⟨ha.life.trans (e.life.trans hb.life.symm),ha.hand.trans (e.hand.trans hb.hand.symm),
    ha.library.trans (e.library.trans hb.library.symm),?_,?_⟩
  · apply alloc.vec.Vec.ext
    rw [ha.graveyard,hb.graveyard,e.graveyard,(ManaOrder.survivors e.board).2]
  · rw [ha.board,hb.board]
    exact (ManaOrder.survivors e.board).1

theorem power {g h} (e : State g h) (p : Player) (target : U8) :
    CombatSnapshot.powerAt g p target = CombatSnapshot.powerAt h p target :=
  ManaOrder.power (e.boards p) target

theorem ledger {g h} (e : State g h) (n k : Nat) :
    CombatAccumulate.hits g n k = CombatAccumulate.hits h n k ∧
      CombatAccumulate.face g n = CombatAccumulate.face h n := by
  have hp := power e
  constructor
  · simp only [CombatAccumulate.hits,CombatLedger.contribution,CombatLedger.point,e.combat,hp,e.active]
  · simp only [CombatAccumulate.face,e.combat,hp,e.active]

theorem hurt {g h} (e : State g h) (life : U16) (p : Player) :
    Seats (TwoDeck.atPlayer (CombatResolution.hurtSeats g life) (TwoDeck.player p))
      (TwoDeck.atPlayer (CombatResolution.hurtSeats h life) (TwoDeck.player p)) := by
  have hl := e.life p
  have hh := e.hand p
  have hlib := e.library p
  have hg := e.graveyard p
  have hb := e.boards p
  have hact := e.active
  constructor <;> cases ha : g.active <;> cases ha' : h.active <;> cases p <;>
    simp_all [CombatResolution.hurtSeats,CombatSnapshot.seatAt,TurnCleanup.seatAt,ManaGame.boardAt,
      TwoDeck.player,TwoDeck.atPlayer,Array.set_val_eq,OpeningTransition.actorIndex,Foundation.other]

set_option maxHeartbeats 3000000 in
theorem resolution {g h a b} (e : State g h)
    (ha : CombatResolution.Effect g a) (hb : CombatResolution.Effect h b) : State a b := by
  obtain ⟨da,fa,la,ma0,ma1,oa0,oa1,hda,hfa,hla,hm0,hm1,ho0,ho1,rfl⟩ := ha
  obtain ⟨db,fb,lb,mb0,mb1,ob0,ob1,hdb,hfb,hlb,hn0,hn1,hp0,hp1,rfl⟩ := hb
  have hd : da = db := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · simp
    · intro k hka hkb
      apply UScalar.eq_of_val_eq
      have hk : k < 80 := by scalar_tac
      have he : CombatMark.amount da k = CombatMark.amount db k := by
        rw [hda k hk,hdb k hk,← e.combat]
        exact (ledger e g.combat.length k).1
      simpa only [CombatMark.amount,getElem!_pos da.val k hka,
        getElem!_pos db.val k hkb] using he
  have hf : fa = fb := by
    apply UScalar.eq_of_val_eq
    rw [hfa,hfb,← e.combat]
    exact (ledger e g.combat.length 0).2
  have hdef : (CombatSnapshot.seatAt g (Foundation.other g.active)).life =
      (CombatSnapshot.seatAt h (Foundation.other h.active)).life := by
    rw [← e.active]
    exact e.life _
  have hl : la = lb := by
    apply UScalar.eq_of_val_eq
    rw [hla,hlb,hdef,hf]
  subst db fb lb
  have e0 := killed (marked (hurt e la .One) hm0 hn0) ho0 hp0
  have e1 := killed (marked (hurt e la .Two) hm1 hn1) ho1 hp1
  constructor
  · exact e.actor
  · exact e.active
  · exact e.turn
  · rfl
  · exact e.rng
  · exact e.nextId
  · exact e.land
  · rfl
  · exact e.kept
  · exact e.declarations
  · exact e.mulligans
  · exact e.bottom
  · simp only [e.active,e.outcome]
  all_goals
    intro p
    cases p <;>
      simp [TurnCleanup.seatAt,ManaGame.boardAt,TwoDeck.player,TwoDeck.atPlayer,
        Array.set_val_eq,List.getElem_set] <;>
      first
      | exact e0.life
      | exact e1.life
      | exact e0.hand
      | exact e1.hand
      | exact e0.library
      | exact e1.library
      | exact e0.graveyard
      | exact e1.graveyard
      | exact e0.board
      | exact e1.board

end ManaOrderResolution
