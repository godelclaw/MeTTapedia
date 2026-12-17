import Mettapedia.Combinatorics.WitnessRigidity.PriorityLift

/-!
# Computable summaries by linear relaxation

Replace attainable observations by all linear functionals
on the row space. The least summary for one failure now
retains a name exactly when its block of rows increases rank.
Repeat on the unselected names for deletion tolerance.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {I X : Type*} [LinearOrder I] {B : I → X → Prop} {D E : Set X}
  {S T U A : Finset I} {x : X} {i j : I} {k m : ℕ}
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {R : I → Set W}

open Module

def dualFailure (R : I → Set W) (i : I) (f : Dual K W) :=
  ∃ r ∈ R i, f r ≠ 0

def earlierRows (R : I → Set W) (S : Finset I) (i : I) :=
  {u | ∃ j ∈ S, j < i ∧ u ∈ R j}

noncomputable def greedy (K : Type*) [Field K] [Module K W] (R : I → Set W) :=
  core (dualFailure (K := K) R) Set.univ 1

theorem greedy_iff : i ∈ greedy K R S ↔
    i ∈ S ∧ ∃ r ∈ R i, r ∉ Submodule.span K (earlierRows R S i) := by
  rw [greedy,mem_core]
  constructor
  · rintro ⟨f,_,A,ha,g⟩
    obtain ⟨r,hr,ne⟩ := g.2.2.1
    have e : A = ∅ := card_eq_zero.mp (by omega)
    subst A
    refine ⟨g.1,r,hr,?_⟩
    have h : Submodule.span K (earlierRows R S i) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro u ⟨j,hj,lt,v⟩
      exact LinearMap.mem_ker.mpr (by
        by_contra hn
        exact lt.not_ge (g.2.2.2 j hj (notMem_empty _) ⟨u,v,hn⟩))
    exact fun m => ne (LinearMap.mem_ker.mp (h m))
  rintro ⟨hi,r,hr,h⟩
  obtain ⟨f,ne,z⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨f,Set.mem_univ _,∅,by simp,hi,notMem_empty _,⟨r,hr,ne⟩,?_⟩
  rintro j hj _ ⟨u,v,e⟩
  apply le_of_not_gt
  intro lt
  have b := Submodule.mem_map_of_mem (f := f)
    (Submodule.subset_span (show u ∈ earlierRows R S i from ⟨j,hj,lt,v⟩))
  rw [z,Submodule.mem_bot] at b
  exact e b

theorem greedy_law (K : Type*) [Field K] [Module K W] (R : I → Set W) :
    ChoiceLaw (greedy K R) := core_law _ _ _

def reading (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    W →ₗ[K] (Dual K W → K) where
  toFun u f := f u
  map_add' u v := funext (fun f => f.map_add u v)
  map_smul' c u := funext (fun f => f.map_smul c u)

omit [LinearOrder I] in
theorem linear_certifies : Certifies (reading K W).range (dualFailure R) Set.univ S := by
  rintro i _ f _ ⟨r,hr,ne⟩
  exact ⟨_,⟨r,rfl⟩,ne,fun g _ h => by
    change g r = 0
    by_contra e
    exact h ⟨r,hr,e⟩⟩

theorem greedy_bound [Module.Finite K W] :
    (greedy K R S).card ≤ finrank K W := by
  have h := (linear_certifies (K := K) (S := S) (R := R)).bound 1
  rw [one_mul] at h
  exact h.trans (reading K W).finrank_range_le

def Models (R : I → Set W) (φ : X → Dual K W) (B : I → X → Prop) (D : Set X) :=
  ∀ i x, x ∈ D → (B i x ↔ dualFailure R i (φ x))

theorem Models.keep {φ : X → Dual K W} (h : Models R φ B D) (S : Finset I) :
    core B D 1 S ⊆ greedy K R S := by
  intro i hi
  obtain ⟨x,hx,A,ha,g⟩ := mem_core.mp hi
  exact mem_core.mpr ⟨φ x,Set.mem_univ _,A,ha,g.1,g.2.1,(h i x hx).mp g.2.2.1,
    fun j hj left fail => g.2.2.2 j hj left ((h j x hx).mpr fail)⟩

theorem Models.summary [Module.Finite K W] {φ : X → Dual K W}
    (h : Models R φ B D) (k : ℕ) :
    let G := passes (greedy K R) k
    (∀ S, G S ⊆ S ∧ (G S).card ≤ k * finrank K W ∧ Preserves B D k S (G S)) ∧
    ∀ S T, G (G S ∪ G T) = G (S ∪ T) := by
  have law := greedy_law K R
  exact ⟨fun S => ⟨(law.passes k).subset S,passes_bound (fun _ => greedy_bound) k S,
    passes_preserve law h.keep k S⟩,(law.passes k).merge⟩

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
