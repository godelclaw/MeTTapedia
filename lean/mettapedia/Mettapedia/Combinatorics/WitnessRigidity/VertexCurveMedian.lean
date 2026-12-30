import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveBalls

/-!
# The exact midpoint of the boundary interpolation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {n k i j : ℕ} {a b x y u v t : ℝ}


theorem mass_at_one (n k : ℕ) : mass n k 1 - core n k 1 = n.choose k := by
  rw [core_next,core_succ]
  simp [mass]

theorem mass_odd (k : ℕ) : mass (2*k+1) k 1 = (2:ℝ)^(2*k+1) / 2 := by
  rw [mass_next,mass,binomialSum,Nat.sum_range_choose_halfway]
  push_cast
  rw [pow_succ,pow_mul]
  norm_num

theorem mass_even (k : ℕ) : mass (2*k) k (1/2) = (2:ℝ)^(2*k) / 2 := by
  have he := mass_odd k
  rw [pascal,core_next,core_succ,pow_succ] at he
  unfold mass at he ⊢
  linarith

def midpoint (n : ℕ) : ℝ :=
  ((n:ℝ) + 1) * (n.choose (n/2) : ℝ) / (2 * ((n/2 : ℕ) + (1:ℝ)))

theorem midpoint_pos (n : ℕ) : 0 < midpoint n := by
  have := Nat.choose_pos (show n / 2 ≤ n by omega)
  unfold midpoint
  positivity

theorem odd_height (k : ℕ) :
    mass (2*k+1) k 1 - core (2*k+1) k 1 = midpoint (2*k+1) := by
  rw [mass_at_one,midpoint,show (2*k+1)/2 = k by omega]
  push_cast
  rw [eq_div_iff (by positivity)]
  ring

theorem even_height (k : ℕ) :
    mass (2*k) k (1/2) - core (2*k) k (1/2) = midpoint (2*k) := by
  have h := linear_piece (show k ≤ 2*k by omega) 1 (1/2)
  have he : mass (2*k) k 1 - mass (2*k) k (1/2) = ((2*k).choose k : ℝ)/2 := by
    unfold mass
    ring
  rw [he,tilt,show 2*k+1-k = k+1 by omega] at h
  rw [midpoint,show 2*k/2 = k by omega]
  push_cast at h ⊢
  rw [eq_div_iff (by positivity)]
  have ha := mass_at_one (2*k) k
  field_simp at h
  linarith only [h,congrArg (fun z : ℝ => z * ((k:ℝ)+1)) ha,
    congrArg (fun z : ℝ => z * ((k:ℝ)+1)) he]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
