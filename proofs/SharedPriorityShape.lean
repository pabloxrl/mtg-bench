import SharedResolverSpec
import SharedActivationSpec
import SharedCastSpec
import SharedLandSpec
import SharedManaSpec
import SharedTriggerSpec
import SharedStageRank

open Aeneas Aeneas.Std mtg_engine
namespace SharedPriorityShape

def shape (g : Game) := (g.turn,g.phase,g.priority_point,g.first_damage_step)
def Same (g r : Game) : Prop := shape r = shape g

theorem stage (g r : Game) (h : Same g r) :
    r.turn = g.turn ∧ SharedStageRank.stage r = SharedStageRank.stage g := by
  simp only [Same,shape,Prod.mk.injEq] at h
  exact ⟨h.1,by simp [SharedStageRank.stage,h.2.1,h.2.2.1,h.2.2.2]⟩

theorem cleanup (g r : Game) (h : SharedCleanup.Post g r) : Same g r := by
  obtain ⟨cleared,removed,frame,_⟩ := h
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := removed
  rw [frame,state]
  rfl

theorem ordinary (g r : Game) (spell : StackSpell) (h : SharedOrdinaryPost.Post g spell r) : Same g r := by
  obtain ⟨grave,added,post⟩ := h
  exact cleanup {g with seats := SpellPost.seated g spell grave} r post

theorem program (g r : Game) (spell : StackSpell) (p : spells.Program) (physical : Bool)
    (h : SharedResolverSpec.Program g spell p physical r) : Same g r := by
  obtain ⟨after,failed,pruned,effects,post,state⟩ := h
  have frame := (SharedConservation.executed g after spell p _ _ failed effects).1
  have h1 : Same g after := by rw [frame]; rfl
  have h2 : Same after pruned := by
    cases physical
    · exact cleanup after pruned post
    · exact ordinary after pruned spell post
  rw [state]
  simp only [SpellProgram.finish]
  split_ifs <;> exact h2.trans h1

theorem damage (g r : Game) (target : Target) (amount : U16) (h : SpellDamage.Effect g target amount r) : Same g r := by
  have frame := (SpellConservation.damage g r target amount h).1
  rw [frame]; rfl

theorem damage_effects (g r : Game) (targets : Targets) (first second : U16)
    (h : SharedDamageBudget.Effects g targets first second r) : Same g r := by
  cases targets with
  | None => subst r; rfl
  | One target => exact damage g r target first h
  | Two a b =>
    obtain ⟨middle,one,two⟩ := h
    exact (damage middle r b second two).trans (damage g middle a first one)

theorem resolver (g r : Game) (spell : StackSpell) (h : SharedResolverSpec.Effect g spell r) : Same g r := by
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    exact program g r spell p false (by simpa only [SharedResolverSpec.Effect,payload] using h)
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p => exact program g r spell p true (by simpa only [SharedResolverSpec.Effect,payload,definition] using h)
    case Damage first second =>
      simp only [SharedResolverSpec.Effect,payload,definition] at h
      obtain ⟨after,pruned,effects,post,state⟩ := h
      have h1 := damage_effects g after spell.targets first second effects
      have h2 := ordinary after pruned spell post
      rw [state]
      simp only [InteractionDamageResolution.finish]
      split_ifs <;> exact h2.trans h1
    all_goals
      simp only [SharedResolverSpec.Effect,payload,definition] at h
      obtain ⟨board,next,batch,_,_,_,_,state⟩ := h
      rw [state]; rfl

theorem land (g r : Game) (i : Usize) (h : DeploymentAPI.Effect g i true [] r) : Same g r := by
  obtain ⟨_,_,hand,board,next,_,_,_,state⟩ := h
  rw [state]; rfl

theorem cast (g r : Game) (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (h : ActivatedPriorityEffect.Cast g i payment targets r) : Same g r := by
  obtain ⟨hand,stack,next,_,_,_,_,state⟩ := h
  rw [state]; rfl

theorem activation (g r : Game) (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (h : ActivatedAnnounceEffect.Effect g id payment targets r) : Same g r := by
  obtain ⟨p,ability,paid,index,stack,_,_,_,_,_,_,_,state⟩ := h
  rw [state]; rfl

theorem placed (g r : Game) (i : Usize) (targets : Targets) (h : SharedTriggerSpec.Placed g i targets r) : Same g r := by
  obtain ⟨entry,batch,stack,_,_,_,_,state⟩ := h
  rw [state]; rfl

theorem removed (g r : Game) (i : Usize) (h : SharedTriggerSpec.Removed g i r) : Same g r := by
  obtain ⟨batch,_,_,state⟩ := h
  rw [state]; rfl

theorem mana (g r : Game) (id : U8) (h : InteractionManaInvariant.Effect g id r) : Same g r := by
  obtain ⟨index,p,next,_,_,_,_,state⟩ := h
  rw [state]; rfl

#print axioms mana
#print axioms stage
#print axioms program
#print axioms resolver
#print axioms land
#print axioms cast
#print axioms activation
#print axioms placed
#print axioms removed
end SharedPriorityShape
