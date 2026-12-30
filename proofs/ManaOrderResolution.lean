import ManaOrderBoundary

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderResolution
open ManaObservation ManaOrder ManaOrderCleanup

/-- The same land projection on the independent natural-valued state vocabulary. -/
def abstractPermanent (p : TwoDeck.Permanent) : TwoDeck.Permanent :=
  if p.token.isNone && (p.card == 0 || p.card == 7 || p.card == 19 || p.card == 37) then {p with tapped := false} else p

theorem abstract_project (p : Permanent) :
    abstractPermanent (TwoDeck.permanent p) = TwoDeck.permanent (permanent p) := by
  unfold abstractPermanent permanent ManaGame.land TwoDeck.permanent
  split <;> rfl

theorem marked_project (damage : Array U16 240#usize) (p : Permanent) :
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
  refine {
    life := ha.life.trans (e.life.trans hb.life.symm),hand := ha.hand.trans (e.hand.trans hb.hand.symm),
    library := ha.library.trans (e.library.trans hb.library.symm),graveyard := ha.graveyard.trans (e.graveyard.trans hb.graveyard.symm),
    board := ⟨?_,?_⟩,colors := ?_}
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
  · have sources {s t : Seat} (effect : CombatResolution.Marked s t damage) :
        ManaColorResources.Equivalent t.board.val s.board.val := by
      apply ManaColorObservation.shape
      have shape := congrArg (List.map (fun p : TwoDeck.Permanent => (p.card,p.tapped,p.token.isNone))) effect.board
      simp only [List.map_map,Function.comp_def,TwoDeck.permanent,CombatMark.marked] at shape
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

theorem killed {a b m n dt} (e : Seats a b)
    (ha : CombatResolution.Killed a m dt) (hb : CombatResolution.Killed b n dt) : Seats m n := by
  refine ⟨ha.life.trans (e.life.trans hb.life.symm),ha.hand.trans (e.hand.trans hb.hand.symm),
    ha.library.trans (e.library.trans hb.library.symm),?_,?_,?_⟩
  · apply alloc.vec.Vec.ext
    rw [ha.graveyard,hb.graveyard,e.graveyard,(ManaOrder.survivors e.board dt).2]
  · rw [ha.board,hb.board]
    exact (ManaOrder.survivors e.board dt).1
  · rw [ha.board,hb.board]
    exact ManaColorOrder.survivors e.colors dt

theorem power {g h} (e : State g h) (p : Player) (target : U8) :
    CombatSnapshot.powerAt g p target = CombatSnapshot.powerAt h p target :=
  ManaOrder.power (e.boards p) target

theorem lookup_observation {g h} (e : State g h) (player : Player) (target : U8)
    {α : Type} (fallback : α) (f k : Permanent → α)
    (hf : ∀ a b, permanent a = permanent b → f a = k b) :
    (match (ManaGame.boardAt g player).find? (fun p => p.id == target) with
      | none => fallback | some a => f a) =
    (match (ManaGame.boardAt h player).find? (fun p => p.id == target) with
      | none => fallback | some b => k b) := by
  have he := lookup_equal e player target
  cases hg : (ManaGame.boardAt g player).find? (fun p => p.id == target) <;>
    cases hh : (ManaGame.boardAt h player).find? (fun p => p.id == target) <;>
    simp only [hg,hh,Option.map_none,Option.map_some,Option.some.injEq,
      Option.noConfusion] at he ⊢
  all_goals first | contradiction | exact hf _ _ he

theorem attributes {g h} (e : State g h) {a b : Permanent}
    (he : permanent a = permanent b) :
    a.id = b.id ∧ a.card = b.card ∧
      AdvancedParticipation.eligible g a = AdvancedParticipation.eligible h b := by
  have hi := congrArg Permanent.id he
  have hc := congrArg Permanent.card he
  simp only [ManaObservation.id,card] at hi hc
  have temp : a.temporary = b.temporary := by simpa only [temporary] using congrArg Permanent.temporary he
  have token : a.token = b.token := by simpa only [ManaObservation.token] using congrArg Permanent.token he
  exact ⟨hi,hc,by simp only [AdvancedParticipation.eligible,hi,hc,temp,token,e.first_step,e.early]⟩

theorem blocker_events {g h} (e : State g h) (c : Combat) {a b : Permanent}
    (he : permanent a = permanent b) :
    AdvancedEvents.blockerEvents g c a = AdvancedEvents.blockerEvents h c b := by
  funext k
  have hat := attributes e he
  unfold AdvancedEvents.blockerEvents
  rw [← e.active]
  apply lookup_observation e (Foundation.other g.active) _ []
  intro x y hxy
  have hxy' := attributes e hxy
  have source : a.temporary = b.temporary := by simpa only [temporary] using congrArg Permanent.temporary he
  have blocker : x.temporary = y.temporary := by simpa only [temporary] using congrArg Permanent.temporary hxy
  simp only [hat.1,hat.2.1,hat.2.2,hxy'.1,hxy'.2.1,hxy'.2.2,source,blocker]

theorem combat_events {g h} (e : State g h) (c : Combat) :
    AdvancedAccumulate.combatEvents g c = AdvancedAccumulate.combatEvents h c := by
  unfold AdvancedAccumulate.combatEvents
  rw [← e.active]
  apply lookup_observation e g.active _ []
  intro a b he
  have hat := attributes e he
  have hb : ∀ n, AdvancedAccumulate.events g c a n = AdvancedAccumulate.events h c b n := by
    intro n
    unfold AdvancedAccumulate.events
    rw [blocker_events e c he]
  have source : a.temporary = b.temporary := by simpa only [temporary] using congrArg Permanent.temporary he
  simp only [hat.2.2,hb,AdvancedAccumulate.playerAmount,hat.2.1,trample_equal e,source]

theorem ledger {g h} (e : State g h) (n : Nat) :
    AdvancedAccumulate.allEvents g n = AdvancedAccumulate.allEvents h n := by
  unfold AdvancedAccumulate.allEvents
  rw [e.combat]
  congr 1
  funext c
  exact combat_events e c


theorem hurt {g h} (e : State g h) (activeLife life : U16) (p : Player) :
    Seats (TwoDeck.atPlayer (CombatResolution.hurtSeats g activeLife life) (TwoDeck.player p))
      (TwoDeck.atPlayer (CombatResolution.hurtSeats h activeLife life) (TwoDeck.player p)) := by
  have hl := e.life p
  have hh := e.hand p
  have hlib := e.library p
  have hg := e.graveyard p
  have hb := e.boards p
  have colors := e.colors p
  have hact := e.active
  constructor <;> cases ha : g.active <;> cases ha' : h.active <;> cases p <;>
    simp_all [CombatResolution.hurtSeats,AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,AdvancedResolve.seatAt,CombatSnapshot.seatAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,
      TwoDeck.player,TwoDeck.atPlayer,Array.set_val_eq,OpeningTransition.actorIndex,Foundation.other]

theorem scalar_array_injective {n : Usize} {a b : Array U16 n}
    (he : a.val.map UScalar.val = b.val.map UScalar.val) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro i hi hj
    apply UScalar.eq_of_val_eq
    have h := congrArg (fun xs : List Nat => xs[i]?) he
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj,Option.map_some,Option.some.injEq] using h


theorem ledger_injective {a b : DamageLedger}
    (he : AdvancedLedger.abstract a = AdvancedLedger.abstract b) : a = b := by
  have hd := scalar_array_injective (congrArg AdvancedLedger.Ledger.damage he)
  have hg := scalar_array_injective (congrArg AdvancedLedger.Ledger.gain he)
  have ht : a.deathtouch = b.deathtouch := by
    apply Aeneas.Std.Array.ext
    exact congrArg AdvancedLedger.Ledger.deathtouch he
  have hf : a.face = b.face := UScalar.eq_of_val_eq (congrArg AdvancedLedger.Ledger.face he)
  cases a; cases b; simp_all [AdvancedLedger.abstract]

set_option maxHeartbeats 500000 in
theorem resolution {g h a b} (e : State g h)
    (ha : CombatResolution.Effect g a) (hb : CombatResolution.Effect h b) : State a b := by
  obtain ⟨da,aa,la,ma0,ma1,oa0,oa1,hda,haa,hla,hm0,hm1,ho0,ho1,rfl⟩ := ha
  obtain ⟨db,ab,lb,mb0,mb1,ob0,ob1,hdb,hab,hlb,hn0,hn1,hp0,hp1,rfl⟩ := hb
  have hd : da = db := by
    apply ledger_injective
    rw [hda,hdb,← e.combat,ledger e]
  subst db
  have hal : aa = ab := by
    apply UScalar.eq_of_val_eq
    rw [haa,hab,← e.active]
    have he := e.life g.active
    change (AdvancedResolve.seatAt g g.active).life = (AdvancedResolve.seatAt h g.active).life at he
    rw [he]
  have hdl : la = lb := by
    apply UScalar.eq_of_val_eq
    rw [hla,hlb,← e.active]
    have he := e.life (Foundation.other g.active)
    change (AdvancedResolve.seatAt g (Foundation.other g.active)).life =
      (AdvancedResolve.seatAt h (Foundation.other g.active)).life at he
    rw [he]
  subst ab lb
  have e0 := killed (marked (hurt e aa la .One) hm0 hn0) ho0 hp0
  have e1 := killed (marked (hurt e aa la .Two) hm1 hn1) ho1 hp1
  constructor
  · exact e.actor
  · exact e.active
  · exact e.turn
  · exact e.phase
  · exact e.rng
  · exact e.nextId
  · exact e.land
  · exact e.combat
  · exact e.kept
  · exact e.declarations
  · exact e.mulligans
  · exact e.bottom
  · simp only [e.active,e.outcome]
  all_goals try exact e.first_step
  all_goals try exact e.early
  all_goals try exact e.priority_point
  all_goals try exact e.priority
  all_goals try exact e.mana
  all_goals try exact e.stack
  all_goals try exact e.triggers
  all_goals
    intro p
    cases p <;>
      simp [TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,TwoDeck.player,TwoDeck.atPlayer,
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
      | exact e0.colors
      | exact e1.colors

end ManaOrderResolution
