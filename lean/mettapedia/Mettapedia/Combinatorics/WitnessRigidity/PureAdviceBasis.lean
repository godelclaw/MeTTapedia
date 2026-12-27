import Mettapedia.Combinatorics.WitnessRigidity.PureAdviceCoefficients

/-!
# Choosing independent linear terms and eliminating their quadratic parts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
open Finset Module Submodule PrefixRank CutGap ScalarAdvice
open scoped Classical

variable {K D I J U : Type*} [Field K] [CommRing D] [Algebra K D]
noncomputable section

theorem interpolate {v : I → D} (ind : LinearIndependent K v) (w : I → D) :
    ∃ T : D →ₗ[K] D, ∀ i, T (v i) = w i := by
  let L := (Finsupp.linearCombination K w).comp ind.repr
  obtain ⟨T,e⟩ := L.exists_extend
  refine ⟨T,fun i => ?_⟩
  let y : span K (Set.range v) := ⟨v i,subset_span ⟨i,rfl⟩⟩
  change (T.comp (span K (Set.range v)).subtype) y = _
  rw [e]
  simp only [L,LinearMap.comp_apply,ind.repr_eq_single i y rfl,
    Finsupp.linearCombination_single,one_smul]

theorem pivots (g : I → base K D) :
    ∃ (s : Set I) (T : D →ₗ[K] D),
      LinearIndependent K (fun i : s => first (g i)) ∧
      (∀ i, first (g i) ∈ span K (Set.range fun j : s => first (g j))) ∧
      ∀ i ∈ s, residual T (g i) = 0 := by
  obtain ⟨s,_,_,le,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K (first ∘ g)) (Set.empty_subset Set.univ)
  rw [Set.image_eq_range _ s] at le
  have li : LinearIndependent K (fun i : s => first (g i)) := ind
  obtain ⟨T,hT⟩ := interpolate li (fun i => second (g i))
  refine ⟨s,T,li,fun i => le ⟨i,Set.mem_univ _,rfl⟩,fun i hi => ?_⟩
  exact sub_eq_zero.mpr (hT ⟨i,hi⟩).symm

def pieces (v : I → D) (w : J → D) : J ⊕ Sym2 I → D :=
  Sum.elim w (Sym2.lift ⟨fun i j => v i * v j,fun _ _ => mul_comm _ _⟩)

def Space (K : Type*) [Field K] [Algebra K D] (v : I → D) (w : J → D) :=
  span K (Set.range (pieces v w))

theorem multiply {v : I → D} {w : J → D} {x y : D}
    (hx : x ∈ span K (Set.range v)) (hy : y ∈ span K (Set.range v)) :
    x*y ∈ Space K v w := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.mpr ?_ : _ ≤ Space K v w) h
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  exact subset_span ⟨Sum.inr s(i,j),rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
