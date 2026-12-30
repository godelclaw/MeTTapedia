import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleDigits

/-!
# Finite estimates simultaneously controlling the low and high intensity ends
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem entropy (hn : 2 ≤ n) (hu : 2 ≤ u) (hx : 1 < ratio n u) :
    intensity n u ≤ optimum n u * (1 + 1/log (ratio n u)) := by
  have hh := (TwoFamilies.finite_bounds (I := Fin n) (by simpa) hu).2.2.1
  rw [Fintype.card_fin] at hh
  exact information (by omega) (by omega) hx hh

theorem pair_le (hn : 2 ≤ n) (hu : 2 ≤ u) : pairPrice n u ≤ optimum n u := by
  have hh := (TwoFamilies.sandwich (I := Fin n) (by simpa) hu).1
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((le_max_left ..).trans hh)) (sq_nonneg _)

theorem split_count (hn : 2 ≤ n) (hu : 2 ≤ u) (hx : 1 < ratio n u) :
    (arrayMinimum (Fin n) u:ℝ) ≤
      (ratio n u+2)*(log n/log (ratio n u)+1) + pairMinimum (Fin n) u + 1 := by
  have hh := (TwoFamilies.sandwich (I := Fin n) (by simpa) hu).2
  rw [Fintype.card_fin] at hh
  have hd := separator (by omega : 0 < n) (by omega : 0 < u) hx
  have hr := Nat.cast_le (α := ℝ) |>.mpr
    (hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hd _) _))
  push_cast at hr
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
  have hl' := Real.log_pos hx
  have hs : (digits n (ratio n u):ℝ) ≤ log n/log (ratio n u)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hp := Nat.ceil_lt_add_one (by linarith : 0 ≤ ratio n u)
  exact hr.trans (add_le_add_left (add_le_add_left
    (mul_le_mul (by linarith) hs (by positivity) (by linarith)) _) _)

theorem split (hn : 2 ≤ n) (hu : 2 ≤ u) (hx : 1 < ratio n u) :
    optimum n u ≤ pairPrice n u +
      (1+2/ratio n u)*(intensity n u+1/ratio n u)+(1/ratio n u)^2 := by
  have he := div_le_div_of_nonneg_right (split_count hn hu hx) (sq_nonneg (ratio n u))
  refine he.trans_eq ?_
  unfold pairPrice density intensity
  have hp : 0 < ratio n u := by linarith
  have hl := Real.log_pos hx
  field_simp
  ring

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
