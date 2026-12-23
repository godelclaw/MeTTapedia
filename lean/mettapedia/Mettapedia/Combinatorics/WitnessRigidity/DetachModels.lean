import Mettapedia.Combinatorics.WitnessRigidity.SumFactorComposition
import Mettapedia.Combinatorics.WitnessRigidity.CrossLocal

/-!
# Exact counts survive a separating additive recoding

Two small models suffice for the local quadratic forms. We compute
their protected differences once. Every disjoint additive image has
the same positive count, even if some negative values are identified.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Detach
open scoped Pointwise
open Module Cross Cross.Ternary SumFactor
variable {Y : Type*} [AddCommGroup Y]

theorem preserve {G : Type*} [AddCommGroup G] {A B : Set G}
    (h : covered A B) (f : G →+ Y) (s : Disjoint (f '' A) (f '' B)) :
    covered (f '' A) (f '' B) ∧ (f '' A).ncard = A.ncard := by
  refine ⟨h.map f,Set.InjOn.ncard_image ?_⟩
  intro a ha b hb e
  by_contra n
  obtain ⟨x,hx,y,hy,u⟩ := h a ha b hb n
  have t : f x = f y := by
    rw [← sub_eq_zero,← map_sub]
    rcases u with u|u <;> rw [u,map_sub,e,sub_self]
  exact Set.disjoint_left.mp s ⟨x,hx,t⟩ ⟨y,hy,rfl⟩

abbrev Letter := F × F

def valid (z : Letter) := z.1 = 0 → z.2 = 0

def arc (s : F) (z : Letter) := (z.2 - s * z.1)^2 - z.1^2

def fan (s : F) (z : Letter) : Letter := (1 + s * z.1) • z

def pos {G : Type*} (p : Letter → G) := p '' {x | valid x}
def neg {G : Type*} (p : Letter → G) := p '' {x | ¬valid x}

theorem arc_model (s : F) : pos (arc s) = {0,-1} ∧ neg (arc s) = {1} := by
  revert s
  simp only [pos,neg,Set.ext_iff,Set.mem_image,Set.mem_ofPred,Set.mem_insert_iff,
    Set.mem_singleton_iff,valid]
  decide

theorem fan_model (s : F) (n : s ≠ 0) :
    pos (fan s) = {(0,0),(-s,0),(-s,1),(-s,-1)} ∧
    neg (fan s) = {(0,1),(0,-1)} := by
  revert n s
  simp only [pos,neg,Set.ext_iff,Set.mem_image,Set.mem_ofPred,Set.mem_insert_iff,
    Set.mem_singleton_iff,valid]
  decide

theorem arc_count (s : F) : covered (pos (arc s)) (neg (arc s)) ∧ (pos (arc s)).ncard = 2 := by
  rw [(arc_model s).1,(arc_model s).2]
  refine ⟨?_,Set.ncard_pair (by decide)⟩
  simp only [covered,protectedPair,Set.mem_insert_iff,Set.mem_singleton_iff,
    forall_eq_or_imp,forall_eq,exists_eq_or_imp,exists_eq_left]
  decide

set_option maxHeartbeats 600000 in
theorem fan_count (s : F) (n : s ≠ 0) :
    covered (pos (fan s)) (neg (fan s)) ∧ (pos (fan s)).ncard = 4 := by
  rw [(fan_model s n).1,(fan_model s n).2]
  constructor
  · intro a ha b hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
      simp only [protectedPair,Set.mem_insert_iff,Set.mem_singleton_iff,exists_eq_or_imp,
        exists_eq_left] <;> revert n s <;> decide
  · rcases (by decide : ∀ s : F, s ≠ 0 → s = 1 ∨ s = -1) s n with rfl|rfl <;>
      rw [Set.ncard_insert_of_notMem (by decide),Set.ncard_insert_of_notMem (by decide),
        Set.ncard_pair (by decide)]

end Mettapedia.Combinatorics.WitnessRigidity.Detach
