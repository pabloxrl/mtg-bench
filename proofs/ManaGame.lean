import Priority
import CombatResolution
import CombatFinish

open Aeneas Aeneas.Std mtg_engine

namespace ManaGame
open Mana Deployment

/-- Resources are counted by the actual board's basic lands. Creature flags and
IDs are retained in the game state but contribute no mana capacity. -/
def ready (board : List Permanent) : Nat := (board.filter available).length

def land (p : Permanent) : Bool := p.card.val == 0 || p.card.val == 7 || p.card.val == 19

def lands (board : List Permanent) : Nat := (board.filter land).length

theorem scanned_prefix (board : List Permanent) (n : Nat) (hn : n ≤ board.length) :
    (scanned (availableAt board) n).length = ((board.take n).filter available).length := by
  induction n with
  | zero => simp [scanned]
  | succ n ih =>
      have hi : n < board.length := by omega
      rw [scanned_succ,List.take_succ_eq_append_getElem hi,List.filter_append,
        List.length_append,List.length_append,ih (by omega)]
      simp only [availableAt,List.getElem?_eq_getElem hi,Option.any_some]
      cases he : available board[n] <;> simp [he]

theorem ready_scanned (board : List Permanent) :
    ready board = (scanned (availableAt board) board.length).length := by
  simpa [ready] using (scanned_prefix board board.length (by omega)).symm

theorem ready_tapped (board : List Permanent) (ids : List Nat)
    (hn : ids.Nodup) (hs : ∀ i ∈ ids, i < board.length ∧ availableAt board i = true) :
    ready (tapped board ids) = ready board - ids.length := by
  simp only [ready_scanned]
  exact ManaChoices.remaining_resources board ids hn hs

theorem lands_tapped (board : List Permanent) (ids : List Nat) :
    lands (tapped board ids) = lands board := by
  have he : (tapped board ids).map land = board.map land := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < board.length := by simpa using h2
      simp only [List.getElem_map,tapped_get board ids i hi]
      split <;> rfl
  have hf (xs : List Permanent) : ((xs.map land).filter id).length = lands xs := by
    simp [lands,List.filter_map,Function.comp_def]
  rw [← hf (tapped board ids),he,hf board]

@[simp] theorem ready_append (a b : List Permanent) : ready (a ++ b) = ready a + ready b := by
  simp [ready,List.filter_append]

@[simp] theorem lands_append (a b : List Permanent) : lands (a ++ b) = lands a + lands b := by
  simp [lands,List.filter_append]

theorem ready_flags {a b : List Permanent} (h : a.map available = b.map available) : ready a = ready b := by
  have he := congrArg (fun flags : List Bool => (flags.filter id).length) h
  simpa [ready,List.filter_map] using he

theorem lands_flags {a b : List Permanent} (h : a.map land = b.map land) : lands a = lands b := by
  have he := congrArg (fun flags : List Bool => (flags.filter id).length) h
  simpa [lands,List.filter_map] using he

theorem flags_set (flag : Permanent → Bool) (board : List Permanent) (i : Nat)
    (old fresh : Permanent) (hi : board[i]? = some old) (hf : flag fresh = flag old) :
    (board.set i fresh).map flag = board.map flag := by
  obtain ⟨hidx,he⟩ := List.getElem_of_getElem? hi
  rw [List.map_set,hf,← he]
  have hm : i < (board.map flag).length := by simpa using hidx
  rw [← List.getElem_map flag (h := hm)]
  exact List.set_getElem_self hm

@[simp] theorem ready_cleared (board : List Permanent) :
    ready (board.map TurnSeats.cleared) = ready board := by
  apply ready_flags
  simp [List.map_map,Function.comp_def,TurnSeats.cleared,available]

@[simp] theorem lands_cleared (board : List Permanent) :
    lands (board.map TurnSeats.cleared) = lands board := by
  apply lands_flags
  simp [List.map_map,Function.comp_def,TurnSeats.cleared,land]

@[simp] theorem ready_untapped (board : List Permanent) :
    ready (board.map TurnSeats.ready) = lands board := by
  simp [ready,lands,List.filter_map,Function.comp_def,TurnSeats.ready,available,land]
  rfl

@[simp] theorem lands_untapped (board : List Permanent) :
    lands (board.map TurnSeats.ready) = lands board := by
  apply lands_flags
  simp [List.map_map,Function.comp_def,TurnSeats.ready,land]

/-- Combat marking changes damage only; lands and their availability are exact. -/
theorem marked {a b damage} (h : CombatResolution.Marked a b damage) :
    lands b.board.val = lands a.board.val ∧ ready b.board.val = ready a.board.val := by
  constructor
  · apply lands_flags
    have he := congrArg (fun ps => ps.map (fun p : TwoDeck.Permanent => p.card == 0 || p.card == 7 || p.card == 19)) h.board
    simp only [List.map_map,Function.comp_def,TwoDeck.permanent,CombatMark.marked] at he
    exact he
  · apply ready_flags
    have he := congrArg (fun ps => ps.map (fun p : TwoDeck.Permanent =>
      (p.card == 0 || p.card == 7 || p.card == 19) && !p.tapped)) h.board
    simp only [List.map_map,Function.comp_def,TwoDeck.permanent,CombatMark.marked] at he
    exact he

theorem lands_survivors (board : List Permanent) (dt : Array Bool 80#usize) : lands (AdvancedDeaths.survivors dt board) = lands board := by
  simp only [lands,AdvancedDeaths.survivors,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  simp only [land,AdvancedDeaths.dead]
  cases hl : p.card.val == 0 || p.card.val == 7 || p.card.val == 19 <;> simp [hl]

theorem ready_survivors (board : List Permanent) (dt : Array Bool 80#usize) : ready (AdvancedDeaths.survivors dt board) = ready board := by
  simp only [ready,AdvancedDeaths.survivors,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  simp only [available,AdvancedDeaths.dead]
  cases hl : p.card.val == 0 || p.card.val == 7 || p.card.val == 19 <;> simp [hl]

/-- State-based creature deaths cannot remove or tap a basic land. -/
theorem killed {a b dt} (h : CombatResolution.Killed a b dt) :
    lands b.board.val = lands a.board.val ∧ ready b.board.val = ready a.board.val := by
  rw [h.board]
  exact ⟨lands_survivors _ _,ready_survivors _ _⟩

/-- The production deployment effect updates only the acting seat's board. -/
theorem deployed {g i isLand ids after} (h : DeploymentAPI.Effect g i isLand ids after) (p : Player) :
    (TurnCleanup.seatAt after p).board.val =
      if p = g.actor then tapped (DeploymentAPI.seat g).board.val ids ++
        [DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!]
      else (TurnCleanup.seatAt g p).board.val := by
  obtain ⟨hand,board,next,hh,hb,hn,rfl⟩ := h
  cases ha : g.actor <;> cases p <;>
    simp [TurnCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player,DeploymentAPI.seat,
      OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,
      ha,Array.set_val_eq,hb]

def Counts (g r : Game) : Prop := ∀ p,
  lands (TurnCleanup.seatAt r p).board.val = lands (TurnCleanup.seatAt g p).board.val ∧
  ready (TurnCleanup.seatAt r p).board.val = ready (TurnCleanup.seatAt g p).board.val

/-- Simultaneous combat damage and deaths preserve both players' land resources. -/
theorem resolved {g r} (h : CombatResolution.Effect g r) : Counts g r := by
  obtain ⟨ledger,al,dl,m0,m1,out0,out1,hd,hf,hl,hm0,hm1,hk0,hk1,rfl⟩ := h
  have h0 := marked hm0
  have h1 := marked hm1
  have k0 := killed hk0
  have k1 := killed hk1
  have b0 := (CombatResolution.hurt_properties g al dl .One).1
  have b1 := (CombatResolution.hurt_properties g al dl .Two).1
  change (TwoDeck.atPlayer (CombatResolution.hurtSeats g al dl) .one).board = _ at b0
  change (TwoDeck.atPlayer (CombatResolution.hurtSeats g al dl) .two).board = _ at b1
  rw [b0] at h0
  rw [b1] at h1
  intro p
  cases p <;> simp only [TurnCleanup.seatAt,TwoDeck.player,TwoDeck.atPlayer,
    Array.set_val_eq,List.getElem_set] <;> simp_all [AdvancedResolve.seatAt,CombatSnapshot.seatAt,TwoDeck.atPlayer,TwoDeck.player]

theorem Counts.trans {g m r} (h : Counts g m) (j : Counts m r) : Counts g r := by
  intro p
  exact ⟨(j p).1.trans (h p).1,(j p).2.trans (h p).2⟩

theorem advanced {g r} (h : CombatFinish.Advance g r) : Counts g r := by
  cases h with
  | pending => intro p; exact ⟨rfl,rfl⟩
  | normal first _ _ he => exact resolved (r := first) he
  | early_terminal first _ _ he _ => exact resolved (r := first) he
  | early_pending first second i hn hf he ho hr hp =>
    rw [hr.1]
    exact resolved (r := first) he
  | early_normal first second last hn hf he ho hr hp hl =>
    have hfirst : Counts g second := by rw [hr.1]; exact resolved (r := first) he
    exact Counts.trans hfirst (resolved (r := last) hl)

/-- Cleanup either waits for discards or untaps precisely the next player. -/
theorem cleaned {g r} (h : TurnCleanup.Effect g r) (p : Player) :
    lands (TurnCleanup.seatAt r p).board.val = lands (TurnCleanup.seatAt g p).board.val ∧
    ready (TurnCleanup.seatAt r p).board.val =
      if r.turn = g.turn ∨ p ≠ Foundation.other g.active then
        ready (TurnCleanup.seatAt g p).board.val
      else lands (TurnCleanup.seatAt g p).board.val := by
  unfold TurnCleanup.Effect at h
  split at h
  · subst r; simp
  · obtain ⟨s0,s1,next,library,hand,turn,h0,h1,hn,ht,hr⟩ := h
    have htne : turn ≠ g.turn := by intro he; rw [he] at ht; omega
    have l0 : lands s0.board.val = lands (TwoDeck.atPlayer g.seats .one).board.val := by rw [h0.board]; simp
    have l1 : lands s1.board.val = lands (TwoDeck.atPlayer g.seats .two).board.val := by rw [h1.board]; simp
    have r0 : ready s0.board.val = ready (TwoDeck.atPlayer g.seats .one).board.val := by rw [h0.board]; simp
    have r1 : ready s1.board.val = ready (TwoDeck.atPlayer g.seats .two).board.val := by rw [h1.board]; simp
    have ln : lands next.board.val = lands (if g.active = .One then s1 else s0).board.val := by rw [hn.board]; simp
    have rn : ready next.board.val = lands (if g.active = .One then s1 else s0).board.val := by rw [hn.board]; simp
    rcases hr with ⟨_,_,_,rfl⟩ | ⟨c,_,_,rfl⟩ <;>
      cases ha : g.active <;> cases p <;>
      simp_all [TurnCleanup.seatAt,TwoDeck.player,TwoDeck.atPlayer,Foundation.other,
        OpeningTransition.actorIndex,Array.set_val_eq]

def boardAt (g : Game) (p : Player) := (TurnCleanup.seatAt g p).board.val

/-- Land entry gives precisely one new untapped source to the acting player. -/
theorem land_deployed {g i after} (h : DeploymentAPI.Effect g i true [] after)
    (hl : (DeploymentAPI.seat g).hand.val[i.val]!.val = 0 ∨
      (DeploymentAPI.seat g).hand.val[i.val]!.val = 7 ∨
      (DeploymentAPI.seat g).hand.val[i.val]!.val = 19) (p : Player) :
    lands (boardAt after p) = lands (boardAt g p) + (if p = g.actor then 1 else 0) ∧
    ready (boardAt after p) = ready (boardAt g p) + (if p = g.actor then 1 else 0) := by
  unfold boardAt
  rw [deployed h]
  by_cases hp : p = g.actor
  · subst p
    simp only [↓reduceIte,tapped_nil,lands_append,ready_append]
    have hb : (DeploymentAPI.seat g).board.val = (TurnCleanup.seatAt g g.actor).board.val := by
      unfold TurnCleanup.seatAt; rw [DeploymentAPI.seat_at]
    rw [hb]
    have hland : land (DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!) = true := by
      change ((DeploymentAPI.seat g).hand.val[i.val]!.val == 0 || (DeploymentAPI.seat g).hand.val[i.val]!.val == 7 || (DeploymentAPI.seat g).hand.val[i.val]!.val == 19) = true
      rcases hl with hl | hl | hl <;> simp only [hl] <;> decide
    have havail : available (DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!) = true := by
      change (_ && !false) = true
      change (land (DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!) && !false) = true
      rw [hland]; rfl
    have he : lands [DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!] = 1 ∧
        ready [DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!] = 1 := by
      simp only [lands,ready,List.filter_cons,List.filter_nil,hland,havail,↓reduceIte,List.length_singleton,and_self]
    rw [he.1,he.2]
    exact ⟨rfl,rfl⟩
  · simp [hp]

/-- A creature consumes exactly its printed cost; combat creatures add no source. -/
theorem cast_deployed {g i ids after} (h : DeploymentAPI.Effect g i false ids after)
    (hl : ¬((DeploymentAPI.seat g).hand.val[i.val]!.val = 0 ∨
      (DeploymentAPI.seat g).hand.val[i.val]!.val = 7 ∨
      (DeploymentAPI.seat g).hand.val[i.val]!.val = 19))
    (hpay : paymentSpec (DeploymentAPI.seat g).board.val
      (DeploymentAPI.seat g).hand.val[i.val]! = some ids) (p : Player) :
    lands (boardAt after p) = lands (boardAt g p) ∧
    ready (boardAt after p) = ready (boardAt g p) -
      (if p = g.actor then ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]! else 0) := by
  have hs := payment_sound _ _ _ hpay
  unfold boardAt
  rw [deployed h]
  by_cases hp : p = g.actor
  · subst p
    simp only [↓reduceIte,lands_append,ready_append,lands_tapped,ready_tapped _ _ hs.1 hs.2.2.1]
    have hb : (DeploymentAPI.seat g).board.val = (TurnCleanup.seatAt g g.actor).board.val := by
      unfold TurnCleanup.seatAt; rw [DeploymentAPI.seat_at]
    rw [hb,hs.2.1]
    have hland : land (DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!) = false := by
      change ((DeploymentAPI.seat g).hand.val[i.val]!.val == 0 || (DeploymentAPI.seat g).hand.val[i.val]!.val == 7 || (DeploymentAPI.seat g).hand.val[i.val]!.val == 19) = false
      have h0 : ((DeploymentAPI.seat g).hand.val[i.val]!.val == 0) = false := by
        apply beq_eq_false_iff_ne.mpr; exact (not_or.mp hl).1
      have h7 : ((DeploymentAPI.seat g).hand.val[i.val]!.val == 7) = false := by
        apply beq_eq_false_iff_ne.mpr; exact (not_or.mp (not_or.mp hl).2).1
      have h19 : ((DeploymentAPI.seat g).hand.val[i.val]!.val == 19) = false := by
        apply beq_eq_false_iff_ne.mpr; exact (not_or.mp (not_or.mp hl).2).2
      rw [h0,h7,h19]; rfl
    have havail : available (DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!) = false := by
      change (land (DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!) && !false) = false
      rw [hland]; rfl
    have he : lands [DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!] = 0 ∧
        ready [DeploymentAPI.entry g (DeploymentAPI.seat g).hand.val[i.val]!] = 0 := by
      simp only [lands,ready,List.filter_cons,List.filter_nil,hland,havail,Bool.false_eq_true,↓reduceIte,List.length_nil,and_self]
    rw [he.1,he.2]
    simp only [Nat.add_zero,ManaTrace.cost,and_self]
  · simp [hp]

def Projection (g : Game) (p : Player) : ManaTrace.Resources :=
  ⟨lands (boardAt g p),ready (boardAt g p),0⟩

/-- Actual accepted land/cast calls have exact explicit-mana realizations for
both players. Rejection, other actions, and history composition are separate. -/
theorem cast_step {decks g} (h : InterfaceSafety.Domain decks g) (actor : Player) (i : Usize) :
    Game.apply g actor (.Cast i) ⦃ r => r.1 = .Ok () → ∀ p,
      ManaTrace.Expanded (Projection g p)
        (if p = g.actor then [.spend (ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]!)] else [])
        (Projection r.2 p) ⦄ := by
  apply WP.spec_mono (Composition.step_refines h actor (.Cast i))
  intro r hr hok p
  obtain ⟨ho,ha,actions,hm,hmem⟩ := hr.1.1.mp hok
  have hp := Priority.menu_cast_main hm hmem
  have hd := DeploymentInvariant.domain h.state.toInv hp ho
  have hmenu : actions = DeploymentMenus.menu g := by
    rcases hp with hp | hp <;> simpa [InterfaceMenu.Menu,ho,hp] using hm
  have hc := (DeploymentMenus.cast_mem g i (by simpa [DeploymentAPI.seat_at] using hd.hand_bound)).mp (hmenu ▸ hmem)
  obtain ⟨hi,c,he,hl,hpay⟩ := hc
  have hec : (DeploymentAPI.seat g).hand.val[i.val]! = c := by
    apply List.getElem!_of_getElem?
    simpa [DeploymentAPI.seat_at] using he
  obtain ⟨ids,hids,heffect⟩ := hr.1.2.2 hok
  have counts := cast_deployed heffect (by simpa only [hec] using hl) hids p
  have budget : ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]! ≤ ready (boardAt g g.actor) := by
    unfold boardAt TurnCleanup.seatAt
    rw [ready_scanned,DeploymentAPI.seat_at,hec]
    simpa only [← hd.actor,DeploymentAPI.seat_at,ManaTrace.cost] using hpay.2
  apply ManaTrace.expand
  rw [counts.1,counts.2]
  by_cases hp : p = g.actor
  · subst p
    simp only [↓reduceIte]
    exact .spend budget (.nil _ _)
  · simp only [hp,↓reduceIte,Nat.sub_zero]
    exact .nil _ _

theorem land_step {decks g} (h : InterfaceSafety.Domain decks g) (actor : Player) (i : Usize) :
    Game.apply g actor (.PlayLand i) ⦃ r => r.1 = .Ok () → ∀ p,
      ManaTrace.Expanded (Projection g p) (if p = g.actor then [.land] else [])
        (Projection r.2 p) ⦄ := by
  apply WP.spec_mono (Composition.step_refines h actor (.PlayLand i))
  intro r hr hok p
  obtain ⟨ho,ha,actions,hm,hmem⟩ := hr.1.1.mp hok
  have hp := Priority.menu_land_main hm hmem
  have hd := DeploymentInvariant.domain h.state.toInv hp ho
  have hmenu : actions = DeploymentMenus.menu g := by
    rcases hp with hp | hp <;> simpa [InterfaceMenu.Menu,ho,hp] using hm
  obtain ⟨hi,⟨c,he,hl⟩,_⟩ := (DeploymentMenus.play_mem g i
    (by simpa [DeploymentAPI.seat_at] using hd.hand_bound)).mp (hmenu ▸ hmem)
  have hec : (DeploymentAPI.seat g).hand.val[i.val]! = c := by
    apply List.getElem!_of_getElem?
    simpa [DeploymentAPI.seat_at] using he
  have counts := land_deployed (hr.1.2.2 hok) (by simpa only [hec] using hl) p
  apply ManaTrace.expand
  rw [counts.1,counts.2]
  by_cases hp : p = g.actor
  · simp only [hp,↓reduceIte]
    exact .land (.nil _ _)
  · simp only [hp,↓reduceIte,Nat.add_zero]
    exact .nil _ _

/-- Tapping an eligible attacker never spends a land resource. -/
theorem attacked {decks g id after} (h : CombatInvariant.Inv decks g)
    (hm : Action.Attack id ∈ CombatAPI.attackMenu g)
    (he : Composition.Effect g (.Attack id) after) : Counts g after := by
  have hm' : Action.Attack id ∈ CombatMenus.attacks g.combat.val (DeploymentAPI.seat g).board.val := by
    simpa [CombatAPI.attackMenu] using hm
  obtain ⟨a,ham,haid,hal,hat,has⟩ := (CombatMenus.attack_mem _ _ _).mp hm'
  obtain ⟨n,q,board,combat,hn,hnq,hqid,hboard,hcombat,rfl⟩ := he
  have hqa : q = a := CombatInvariant.board_id_unique h g.actor q a
    (by simpa using List.mem_of_getElem? hnq) (by simpa using ham) (hqid.trans haid.symm)
  have hf : available {q with tapped := !Keywords.vigilance q.card.val} = available q := by
    subst q
    have hl : (a.card.val == 0 || a.card.val == 7 || a.card.val == 19) = false := by
      simpa only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, not_or, and_assoc] using hal
    simp only [available,hl,Bool.false_and]
  have hb : lands board.val = lands (DeploymentAPI.seat g).board.val ∧
      ready board.val = ready (DeploymentAPI.seat g).board.val := by
    rw [hboard]
    exact ⟨lands_flags (flags_set land _ n.val q _ hnq rfl),
      ready_flags (flags_set available _ n.val q _ hnq hf)⟩
  intro p
  cases ha : g.actor <;> cases p <;>
    simp_all [TurnCleanup.seatAt,TwoDeck.player,TwoDeck.atPlayer,Array.set_val_eq,
      OpeningTransition.actorIndex,DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin]

/-- Rooted resource witnesses need no caller-supplied validity or payment premise. -/
theorem initialized_deployment (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ g =>
      (∀ actor i, Game.apply g actor (.Cast i) ⦃ r => r.1 = .Ok () → ∀ p,
        ManaTrace.Expanded (Projection g p)
          (if p = g.actor then [.spend (ManaTrace.cost (DeploymentAPI.seat g).hand.val[i.val]!)] else [])
          (Projection r.2 p) ⦄) ∧
      (∀ actor i, Game.apply g actor (.PlayLand i) ⦃ r => r.1 = .Ok () → ∀ p,
        ManaTrace.Expanded (Projection g p) (if p = g.actor then [.land] else [])
          (Projection r.2 p) ⦄) ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks xs)
  rintro g ⟨initial,hi,history,h⟩
  exact ⟨cast_step h,land_step h⟩

end ManaGame
