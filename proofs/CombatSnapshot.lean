import CombatEntry
import CombatPending
import CombatMark
import AdvancedAccumulate

open Aeneas Aeneas.Std mtg_engine

namespace CombatSnapshot
open CombatInvariant CombatAllocation CombatPending

def seatAt (g : Game) (p : Player) := TwoDeck.atPlayer g.seats (TwoDeck.player p)
def powerAt (g : Game) (p : Player) (id : U8) : Nat :=
  ((((seatAt g p).board.val).find? (fun q => q.id == id)).map (fun q => TwoDeck.combatPower (TwoDeck.permanent q))).getD 0

structure Domain (g : Game) extends CombatPending.Domain g : Prop where
  boards : ∀ p, (seatAt g p).board.length ≤ 40
  graves : ∀ p, (seatAt g p).graveyard.length ≤ 40
  cards : ∀ p, ∀ q ∈ (seatAt g p).board.val, q.card.val < 52
  physical : ∀ player, ∀ p ∈ (seatAt g player).board.val, p.token = none
  counters : ∀ player, ∀ p ∈ (seatAt g player).board.val, p.plus_one_counters.val = 0
  temporary : SpellTemporaryBounds.Bounded 18 g
  ids : ∀ p, ∀ q ∈ (seatAt g p).board.val, q.id.val < 80
  marked_bound : ∀ p, ∀ q ∈ (seatAt g p).board.val, q.damage.val ≤ 240
  unique_boards : ∀ p, ∀ a ∈ (seatAt g p).board.val, ∀ b ∈ (seatAt g p).board.val, a.id = b.id → a = b
  references : ∀ c ∈ g.combat.val,
    c.assigned.length = c.blockers.length ∧ c.blockers.length ≤ 40 ∧ c.attacker.val < 80 ∧
    ∀ id ∈ c.blockers.val, ∃ p ∈ (seatAt g (Foundation.other g.active)).board.val, p.id = id

theorem board_id_bound {decks g} (h : Inv decks g) (player : Player)
    (p : Permanent) (hp : p ∈ (seatAt g player).board.val) : p.id.val < 80 := by
  have hm : p.id.val ∈ TwoDeck.boardIds (TwoDeck.abstract g) := by
    cases player
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨TwoDeck.permanent p, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨TwoDeck.permanent p, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
  have hb := h.valid.2.2.1 p.id.val hm
  have hn := h.valid.2.2.2.1
  omega

theorem domain {decks g} (h : Inv decks g) : Domain g := by
  refine ⟨CombatPending.domain h, ?_, ?_, ?_, (fun player p hp => (DeploymentInvariant.plain_at h player p hp).1), (fun player p hp => (DeploymentInvariant.plain_at h player p hp).2), DeploymentInvariant.temporary_bound h, board_id_bound h, ?_, ?_, ?_⟩
  · intro p
    simpa [TwoDeck.abstract, TwoDeck.seat, seatAt] using (h.valid.1 (TwoDeck.player p)).2.2.2.2.2.1
  · intro p
    simpa [TwoDeck.abstract, TwoDeck.seat, seatAt] using (h.valid.1 (TwoDeck.player p)).2.2.2.2.1
  · intro p q hq
    exact ((h.valid.1 (TwoDeck.player p)).2.2.2.2.2.2 (TwoDeck.permanent q) (List.mem_map.mpr ⟨q,hq,rfl⟩)).1
  · intro p q hq
    exact ((h.valid.1 (TwoDeck.player p)).2.2.2.2.2.2 (TwoDeck.permanent q) (List.mem_map.mpr ⟨q,hq,rfl⟩)).2.1
  · intro p a ha b hb hid
    exact board_id_unique h p a b ha hb hid
  · intro c hc
    have hcm : TwoDeck.combat c ∈ (TwoDeck.abstract g).combat := List.mem_map.mpr ⟨c,hc,rfl⟩
    have he := CombatState.entries h.valid (TwoDeck.combat c) hcm
    have hlen : c.assigned.length = c.blockers.length := by simpa [TwoDeck.combat] using he.2.1
    have hb := CombatPending.assignment_bound h c hc
    obtain ⟨a, ha, hid, _⟩ := CombatPending.attacker h c hc
    refine ⟨hlen, by omega, ?_, ?_⟩
    · rw [← hid]; exact board_id_bound h g.active a ha
    · intro id hi
      have hm : id.val ∈ (TwoDeck.combat c).blockers := List.mem_map.mpr ⟨id,hi,rfl⟩
      obtain ⟨b,hb,hid,_,_⟩ := he.2.2.2.1 id.val hm
      have hother : TwoDeck.other (TwoDeck.player g.active) = TwoDeck.player (Foundation.other g.active) := by cases g.active <;> rfl
      simp only [TwoDeck.abstract, hother, TwoDeck.seat] at hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      refine ⟨p,hp,?_⟩
      change p.id.val = id.val at hid
      scalar_tac

theorem Domain.phase_actor {g} (h : Domain g) (phase : Phase) (actor : Player) :
    Domain {g with phase, actor} :=
  ⟨h.toDomain.phase_actor phase actor, h.boards, h.graves, h.cards, h.physical, h.counters, h.temporary, h.ids,
    h.marked_bound, h.unique_boards, h.references⟩

theorem Domain.temporary_at {g} (h : Domain g) (player : Player)
    (p : Permanent) (hp : p ∈ (seatAt g player).board.val) : SpellTemporaryBounds.Stats 18 p := by
  cases player
  · exact h.temporary 0 p hp
  · exact h.temporary 1 p hp

theorem Domain.basic {g} (h : Domain g) : AdvancedAccumulate.Domain g := by
  refine ⟨h.boards,h.unique_boards,h.cards,?_,h.ids,h.physical,h.counters⟩
  intro player p hp
  have temp := h.temporary_at player p hp
  have base := (CombatPending.power_facts p.card (h.cards player p hp))
  simp only [SpellTemporaryBounds.Stats] at temp
  omega

theorem Domain.effective_toughness {g} (h : Domain g) (player : Player)
    (p : Permanent) (hp : p ∈ (seatAt g player).board.val) :
    0 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
    ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 25 := by
  have temp := h.temporary_at player p hp
  have base := SpellRegistry.base_toughness p.card (h.cards player p hp)
  simp only [SpellTemporaryBounds.Stats] at temp
  omega

theorem power_lookup {g} (h : Domain g) (player : Player) (p : Permanent)
    (hp : p ∈ (seatAt g player).board.val) : powerAt g player p.id = TwoDeck.combatPower (TwoDeck.permanent p) := by
  unfold powerAt
  cases hf : (seatAt g player).board.val.find? (fun q => q.id == p.id) with
  | none =>
    have he := List.find?_eq_none.mp hf p hp
    simp at he
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hi : q.id = p.id := by simpa using List.find?_some hf
    have he := h.unique_boards player q hq p hp hi
    simp [he]

theorem blocker_power {g} (h : Domain g) (c : Combat) (hc : c ∈ g.combat.val)
    (id : U8) (hi : id ∈ c.blockers.val) : powerAt g (Foundation.other g.active) id ≤ 23 := by
  obtain ⟨p,hp,hid⟩ := (h.references c hc).2.2.2 id hi
  rw [← hid, power_lookup h _ p hp]
  have base := (CombatPending.power_facts p.card (h.cards _ p hp)).2
  have temp : SpellTemporaryBounds.Stats 18 p := by
    cases player : Foundation.other g.active
    · exact h.temporary 0 p (by simpa [player,seatAt,TwoDeck.player,TwoDeck.atPlayer] using hp)
    · exact h.temporary 1 p (by simpa [player,seatAt,TwoDeck.player,TwoDeck.atPlayer] using hp)
  have physical := h.physical _ p hp
  have counter := h.counters _ p hp
  simp only [TwoDeck.combatPower,TwoDeck.permanent,SpellTemporaryBounds.Stats,physical,counter,Option.isSome_none,Bool.false_eq_true,ite_false,Int.natCast_zero,Int.add_zero] at *
  omega

theorem assigned_point {g} (h : Domain g) (c : Combat) (hc : c ∈ g.combat.val)
    (n : Nat) (hn : n < c.assigned.val.length) : c.assigned.val[n].val ≤ 23 := by
  have hb := (h.assignments c hc).2
  have hm : c.assigned.val[n].val ∈ c.assigned.val.map UScalar.val := List.mem_map.mpr ⟨_,List.getElem_mem hn,rfl⟩
  have he : c.assigned.val[n].val ≤ total c.assigned.val := by
    exact List.single_le_sum (by intros; omega) _ hm
  omega

end CombatSnapshot
