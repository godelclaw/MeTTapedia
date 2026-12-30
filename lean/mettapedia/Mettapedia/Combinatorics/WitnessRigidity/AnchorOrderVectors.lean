import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderGram
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPentagons

/-!
# A real orthogonal representation of the complementary five cycles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open SpokeFit PatternRate
namespace Pentagon

def rot (a b c d : ℝ) (i : Point) : Fin 6 → ℝ :=
  ![![d,a,b,c,c,b],![d,b,a,b,c,c],![d,c,b,a,b,c],![d,c,c,b,a,b],![d,b,c,c,b,a]] i

theorem rot_self (a b c d : ℝ) (i : Point) :
    Gram.dot (rot a b c d i) (rot a b c d i) = d^2 + a^2 + 2*b^2 + 2*c^2 := by
  fin_cases i <;> simp [Gram.dot,rot,Fin.sum_univ_succ] <;> ring

theorem rot_next (a b c d : ℝ) (i : Point) :
    Gram.dot (rot a b c d i) (rot a b c d (i+1)) = d^2 + 2*a*b + 2*b*c + c^2 := by
  fin_cases i <;> simp [Gram.dot,rot,Fin.sum_univ_succ] <;> ring

def proj (x : Letter) := if x.1 then 2*x.2 else x.2

theorem proj_step : ∀ (x y : Letter), x ≠ y → (x.1 == y.1 && adj x.1 x.2 y.2) = true →
    proj y = proj x + 1 ∨ proj x = proj y + 1 := by
  decide +kernel

def ratio := (Real.sqrt 5 - 1)/2
def center := Real.sqrt 5 / 5
def vector (x : Letter) :=
  rot (1-center) (-center) (ratio-center) (Real.sqrt ratio) (proj x)

theorem ratio_pos : 0 < ratio := by
  unfold ratio
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]

theorem norm_vector (x : Letter) :
    Gram.dot (vector x) (vector x) = ratio * Real.sqrt 5 := by
  rw [vector,rot_self,Real.sq_sqrt ratio_pos.le]
  unfold ratio center
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem handle (x : Letter) : vector x 0 = Real.sqrt ratio := by
  unfold vector
  generalize proj x = i
  fin_cases i <;> rfl

theorem orthogonal {x y : Letter} (hne : x ≠ y) (hg : layout.frame.good x y) :
    Gram.dot (vector x) (vector y) = 0 := by
  have he (i : Point) : Gram.dot
      (rot (1-center) (-center) (ratio-center) (Real.sqrt ratio) i)
      (rot (1-center) (-center) (ratio-center) (Real.sqrt ratio) (i+1)) = 0 := by
    rw [rot_next,Real.sq_sqrt ratio_pos.le]
    unfold center ratio
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  unfold vector
  rcases proj_step x y hne (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hg.1,hg.2⟩) with h|h
  · rw [h,he]
  rw [h]
  simpa only [Gram.dot,mul_comm] using he (proj y)

end Pentagon
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
