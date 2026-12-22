import ManaDecisions

open Aeneas Aeneas.Std mtg_engine
namespace ManaAbilityTransport
open ManaView ManaObservation

theorem paid_unique {ability source pool payment a b}
    (left : ActivatedCostSpec.Paid ability source pool payment a)
    (right : ActivatedCostSpec.Paid ability source pool payment b) : a = b := by
  have tapped := left.2.2.1.trans right.2.2.1.symm
  have pools : a.pool = b.pool := by
    have ha := left.2.2.2
    have hb := right.2.2.2
    cases effect : ability.effect with
    | Mana kind amount =>
      simp only [effect] at ha hb
      exact InteractionPaymentComplete.amounts_injective _ _ (ha.2.2.2.trans hb.2.2.2.symm)
    | Program program =>
      simp only [effect] at ha hb
      exact ManaCastTransport.remaining_unique pool payment _ _ (fun j hj => (ha.2 j hj).2) (fun j hj => (hb.2 j hj).2)
  cases a; cases b; simp_all

theorem nonland_flags (p : Permanent) (tap : Bool) (nonland : ¬TwoDeck.land p.card.val) :
    Mana.available p = false ∧ Mana.available {p with tapped := tap} = false ∧
      ∀ color, Mana.matching color p = false ∧ Mana.matching color {p with tapped := tap} = false := by
  have land : ManaGame.land p = false := by
    apply Bool.eq_false_iff.mpr
    simpa [ManaGame.land,TwoDeck.land,or_assoc] using nonland
  have basic : (p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37) = false := land
  simp [Mana.available,Mana.matching,basic]

theorem colors_set (ps : List Permanent) (index : Nat) (p : Permanent) (tap : Bool)
    (lookup : ps[index]? = some p) (nonland : ¬TwoDeck.land p.card.val) :
    ManaColorResources.Equivalent (ps.set index {p with tapped := tap}) ps := by
  have flags := nonland_flags p tap nonland
  constructor
  · have count := ManaColorResources.filter_set ps Mana.available index p {p with tapped := tap} lookup
    simpa only [ManaColorResources.total,flags.1,flags.2.1,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using count
  · intro color
    have count := ManaColorResources.filter_set ps (Mana.matching color) index p {p with tapped := tap} lookup
    simpa only [ManaColorResources.count,(flags.2.2 color).1,(flags.2.2 color).2,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using count

/-- Corresponding nonland sources pay the same typed costs and capture the same
    program. Their effects are compared only when that captured object resolves. -/
theorem announces {decks g h a b id payment targets} (same : Same g h)
    (domain : ActivatedGlobal.Live decks g)
    (left : ActivatedAnnounceEffect.Effect g id payment targets a)
    (right : ActivatedAnnounceEffect.Effect h id payment targets b) : Same a b := by
  obtain ⟨p,ability,paid,i,stack,member,identity,definition,cost,legal,lookup,push,frame⟩ := left
  obtain ⟨q,ability',paid',j,stack',member',identity',definition',cost',legal',lookup',push',frame'⟩ := right
  have before := ManaTransport.seat_boards same
  rw [← DeploymentAPI.activation_seat,← DeploymentAPI.activation_seat] at before
  have hi : (ManaGame.boardAt g g.actor)[i.val]? = some p := by
    simpa only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,InteractionInventory.actor_seat] using lookup
  have hj : (ManaGame.boardAt h g.actor)[j.val]? = some q := by
    rw [same.actor]
    simpa only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,InteractionInventory.actor_seat] using lookup'
  obtain ⟨index,projected⟩ := ManaDecisions.board_index same domain g.actor hi hj (identity.trans identity'.symm)
  have iSame : i = j := UScalar.eq_of_val_eq index
  subst j
  have nonland := ActivatedManaEvents.nonland definition
  have nonland' := ActivatedManaEvents.nonland definition'
  have raw : p = q := by
    have flag : ManaGame.land p = false := by apply Bool.eq_false_iff.mpr; simpa [ManaGame.land,TwoDeck.land,or_assoc] using nonland
    have flag' : ManaGame.land q = false := by apply Bool.eq_false_iff.mpr; simpa [ManaGame.land,TwoDeck.land,or_assoc] using nonland'
    simpa only [permanent,flag,flag',Bool.false_eq_true,↓reduceIte] using projected
  subst q
  have abilitySame : ability = ability' := by simpa using definition.symm.trans definition'
  subst ability'
  have paidSame := paid_unique cost (by simpa only [pool_same same] using cost')
  subst paid'
  have stackEqual : stack = stack' := by
    apply alloc.vec.Vec.ext
    cases effect : ability.effect <;>
      simp only [ActivatedExecution.StackResult,effect] at push push' <;>
      simp only [push,push',same.stack,same.actor]
  have updated : Equivalent
      ((InteractionActivation.seat g).board.set i {p with tapped := paid.tapped}).val
      ((InteractionActivation.seat h).board.set i {p with tapped := paid.tapped}).val := by
    constructor
    · simp only [alloc.vec.Vec.set_val_eq,board,List.map_set]
      exact congrArg (fun xs => xs.set i.val (permanent {p with tapped := paid.tapped})) before.1
    · have l := (colors_set _ i.val p paid.tapped lookup nonland).1
      have r := (colors_set _ i.val p paid.tapped lookup' nonland).1
      change ManaColorResources.total _ = ManaColorResources.total _
      rw [alloc.vec.Vec.set_val_eq,alloc.vec.Vec.set_val_eq,l,r]
      exact before.2
  have colors : ManaColorResources.Equivalent
      ((InteractionActivation.seat g).board.set i {p with tapped := paid.tapped}).val
      ((InteractionActivation.seat h).board.set i {p with tapped := paid.tapped}).val := by
    have old := same.colors g.actor
    have l := colors_set _ i.val p paid.tapped lookup nonland
    have r := colors_set _ i.val p paid.tapped lookup' nonland
    have old' : ManaColorResources.Equivalent (InteractionActivation.seat g).board.val
        (InteractionActivation.seat h).board.val := by
      have actors := same.actor
      cases ga : g.actor <;> cases hb : h.actor <;>
        simp_all [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,
          InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player]
    simpa only [alloc.vec.Vec.set_val_eq,ManaColorResources.Equivalent] using And.intro (l.1.trans (old'.1.trans r.1.symm)) (fun color => (l.2 color).trans ((old'.2 color).trans (r.2 color).symm))
  rw [frame,frame']
  refine {same with
    priority := by rw [same.priority],
    mana := by rw [same.mana,same.actor],stack := stackEqual,
    life := ?_,hand := ?_,library := ?_,graveyard := ?_,boards := ?_,colors := ?_}
  all_goals
    intro player
    have life := same.life player
    have hand := same.hand player
    have library := same.library player
    have grave := same.graveyard player
    have board := same.boards player
    have oldColors := same.colors player
    cases actor : g.actor <;> cases player <;>
      simp_all [TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,InteractionActivation.seat,
        TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,Array.set_val_eq,← same.actor]

#print axioms announces
end ManaAbilityTransport
