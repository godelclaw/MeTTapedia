import Mettapedia.Combinatorics.WitnessRigidity.GaussianCoverRank

/-!
# Rank three over the fraction field of the complex Laurent ring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
open AddMonoidAlgebra GaussianTerm GaussianStar Finset
open scoped Classical

open scoped nonZeroDivisors

variable {R : Type*}

abbrev K := FractionRing P

noncomputable def entry : Term →* K where
  toFun x := algebraMap P K x.pol
  map_one' := by simp
  map_mul' x z := by simp

noncomputable def matrix (u : R → Col → Term) := Matrix.of fun r j => entry (u r j)

theorem clear_denominators {u : R → Col → Term} {v : Col → K}
    (n : ∀ i, v i ≠ 0) (e : ∀ r, ∑ j, v j * entry (u r j) = 0) :
    ∃ c : Col → P, (∀ j, c j ≠ 0) ∧ ∀ r, ∑ j, c j * (u r j).pol = 0 := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite P⁰ v
  have rep (j) : ∃ p : P, algebraMap P K p = algebraMap P K b.val * v j := by
    rw [← Algebra.smul_def]
    exact hb j
  choose c hc using rep
  refine ⟨c,fun j z => ?_,fun r => ?_⟩
  · have nz := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) b.property
    apply mul_ne_zero nz (n j)
    rw [← hc,z,map_zero]
  apply IsFractionRing.injective P K
  have h : ∑ j, v j * algebraMap P K (u r j).pol = 0 := e r
  simp only [map_sum,map_mul,hc,mul_assoc,← Finset.mul_sum,h,mul_zero,map_zero]

/-- Every part spans a proper subspace of the original three-dimensional row space.
The full-support relation can have rational function coefficients. -/
theorem four [Finite R] (u : R → Col → Term) (v : Col → K)
    (n : ∀ i, v i ≠ 0) (e : ∀ r, ∑ j, v j * entry (u r j) = 0)
    (distinct : Laurent.Distinct (matrix u) id) (rank : (matrix u).rank = 3) :
    Laurent.Partition (matrix u) 2 4 := by
  obtain ⟨c,p,law⟩ := clear_denominators n e
  exact four_classes (φ := entry) (y := u) p (fun _ _ => rfl) law distinct rank.le

end Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
