import Mettapedia.Combinatorics.WitnessRigidity.FairCubeDeviation

/-!
# Sharp stability in the sum of the worst of the two conditional biases
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}

def distance (w v : Table I) := ∑ x, ∑ y, |w x y - v x y|
def error (w : Table I) (i : I) := ∑ x, ∑ y, defect w i x y

theorem reindex (g : Table I) : (∑ d, ∑ x, g x (diff x d)) = ∑ x, ∑ y, g x y := by
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_translate x (g x)

theorem split_distance (w : Table I) :
    distance w (balance w) = ∑ d, ∑ x, |slice w d x - avg (slice w d)| := by
  have he := reindex (fun x y => |w x y - balance w x y|)
  simpa only [distance,balance,noise,cancel,slice,avg,weight] using he.symm

theorem split_step (w : Table I) (i : I) :
    (∑ d, step (slice w d) i) = ∑ x, ∑ y, |w x y - w (flip i x) (flip i y)| := by
  simp only [step,slice,diff_flip]
  exact reindex (fun x y => |w x y - w (flip i x) (flip i y)|)

theorem count (w : Table I) (i : I) : error w i = 2 * ∑ d, step (slice w d) i := by
  rw [split_step,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [identity,sum_add_distrib,two_mul]
  have h := Equiv.sum_comp (toggle i) (fun y => |w x y - w (flip i x) (flip i y)|)
  simpa only [show ∀ y, toggle i y = flip i y from fun _ => rfl,twice] using
    congrArg ((∑ y, |w x y - w (flip i x) (flip i y)|) + ·) h

theorem stability (w : Table I) : 4 * distance w (balance w) ≤ ∑ i, error w i := by
  simp_rw [count]
  rw [split_distance,← mul_sum,sum_comm (f := fun i d => step (slice w d) i)]
  have he := sum_le_sum (s := univ) (fun d _ => deviation (slice w d))
  rw [← mul_sum] at he
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
