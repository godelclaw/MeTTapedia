import Mettapedia.Combinatorics.WitnessRigidity.FairCubeStability

/-!
# Equality in every nonzero dimension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}

def halfTable (k : I) : Table I := fun x _ => if x k then 1 else 0

theorem uniform (k : I) (x y : Vec I) : balance (halfTable k) x y = 1/2 := by
  change (∑ a : Vec I, if a k then (1:ℝ) else 0) / size I = 1/2
  rw [div_eq_div_iff (size_pos I).ne' (by norm_num)]
  linarith [half k 1]

theorem half_distance (k : I) :
    distance (halfTable k) (balance (halfTable k)) = size I * size I / 2 := by
  have he (x y : Vec I) : |halfTable k x y - balance (halfTable k) x y| = 1/2 := by
    rw [uniform]
    unfold halfTable
    split <;> norm_num
  simp only [distance,he,sum_const,card_univ,nsmul_eq_mul,size]
  ring

omit [Fintype I] in
theorem half_defect (k i : I) (x y : Vec I) :
    defect (halfTable k) i x y = if i = k then 2 else 0 := by
  rw [identity]
  by_cases h : i = k
  · subst i
    cases he : x k <;> norm_num [halfTable,flip_at,he]
  simp [halfTable,flip_else (Ne.symm h),h]

theorem sharp (k : I) :
    0 < distance (halfTable k) (balance (halfTable k)) ∧
    4 * distance (halfTable k) (balance (halfTable k)) = ∑ i, error (halfTable k) i := by
  rw [half_distance]
  refine ⟨by have := size_pos I; positivity,?_⟩
  simp only [error,half_defect,sum_const,card_univ,nsmul_eq_mul,← mul_sum,size]
  simp
  ring

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
