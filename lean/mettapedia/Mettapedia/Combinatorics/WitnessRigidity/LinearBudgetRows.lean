import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetRatio

/-!
# A change of rows for eliminating one budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
open Finset JointTest
open scoped Classical

variable {I X : Type*} [Fintype X]

noncomputable section

def point (x : X) (y : X) : ℝ := if y = x then 1 else 0

theorem at_point (x : X) (f : X → ℝ) : mean (point x) f = f x := by
  simp [mean,point,ite_mul]

/-- Every new row is a nonnegative combination satisfying the
eliminated inequality. Diagonal positions retain individual good rows. -/
def row (a : X → ℝ) (z : X × X) (i : X) : ℝ :=
  if a z.1 ≤ 0 then point z.1 i
  else if a z.2 < 0 then (-a z.2)*point z.1 i + a z.1*point z.2 i
  else 0

omit [Fintype X] in
theorem row_nonneg (a : X → ℝ) (z : X × X) (i : X) : 0 ≤ row a z i := by
  have hp (x : X) : 0 ≤ point x i := by simp [point];split <;> norm_num
  unfold row
  split
  · exact hp _
  · next h =>
    split
    · next ht =>
      exact add_nonneg (mul_nonneg (neg_nonneg.mpr ht.le) (hp _))
        (mul_nonneg (le_of_not_ge h) (hp _))
    exact le_rfl

theorem row_first (a f : X → ℝ) {x : X} (hx : a x ≤ 0) (y : X) :
    mean (row a (x,y)) f = f x := by
  simp only [mean,row,hx,ite_true]
  exact at_point x f

theorem row_pair (a f : X → ℝ) {x y : X} (hx : 0 < a x) (hy : a y < 0) :
    mean (row a (x,y)) f = (-a y)*f x + a x*f y := by
  conv => rhs; rw [← at_point x f,← at_point y f]
  simp only [mean,row,ite_eq_right hx.not_ge,hy,ite_true,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem row_pass (a : X → ℝ) (z : X × X) : mean (row a z) a ≤ 0 := by
  rcases z with ⟨x,y⟩
  rcases le_or_gt (a x) 0 with h|h
  · rwa [row_first _ _ h]
  by_cases hy : a y < 0
  · rw [row_pair _ _ h hy]
    exact le_of_eq (by ring)
  · simp [mean,row,h.not_ge,hy]

variable {Y : Type*} [Fintype Y]

def pull (L : Y → X → ℝ) (f : X → ℝ) (y : Y) := mean (L y) f

def push (L : Y → X → ℝ) (p : Y → ℝ) (x : X) := ∑ y, p y * L y x

theorem integrate (L : Y → X → ℝ) (p : Y → ℝ) (f : X → ℝ) :
    mean (push L p) f = mean p (pull L f) := by
  simp only [push,pull,mean,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
