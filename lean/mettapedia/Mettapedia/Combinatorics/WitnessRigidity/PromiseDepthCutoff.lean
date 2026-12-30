import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthShift

/-!
# Choosing the width cutoff at a prescribed error probability
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {x y z a b n m k δ U : ℝ} {w d : ℕ}

def slope (x y : ℝ) := log (1/y) / log (y/x)

theorem sparse_error (hk : 0 < k) (hd : 0 < δ) (hu : log (k/δ) ≤ U)
    (hz : z ≤ 1) (hw : U ≤ d*z) : k * (1-z)^d ≤ δ := by
  have hh : (1-z)^d ≤ exp (-U) := by
    have hc : 1-z ≤ exp (-z) := by linarith only [Real.add_one_le_exp (-z)]
    apply (pow_le_pow_left₀ (sub_nonneg.mpr hz) hc d).trans
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr (by linarith)
  apply (mul_le_mul_of_nonneg_left hh hk.le).trans
  apply (Real.log_le_log_iff (by positivity) hd).mp
  rw [log_mul hk.ne' (by positivity),log_exp]
  rw [log_div hk.ne' hd.ne'] at hu
  linarith

theorem cutoff (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hk : 0 < k) (hd : 0 < δ) (hn : 0 < n) (hu : 1 ≤ U)
    (hk' : log (k/δ) ≤ U) (hs : δ*n ≤ 2*(d:ℝ)) :
    ∃ w : ℕ, k * (1-(x/y)^w)^d ≤ δ ∧
      slope x y * (log n - log (2*U/δ)) ≤ (w+1:ℝ)*log (1/y) := by
  have hp := hx.trans hxy
  have ht := log_pos ((one_lt_div hx).mpr hxy)
  have he := log_pos ((one_lt_div hp).mpr hy)
  have hu' : 0 < U := by linarith
  let f := (log n - log (2*U/δ)) / log (y/x)
  let w := ⌊f⌋₊
  refine ⟨w,?_,?_⟩
  · by_cases hw : w = 0
    · have hpos : d ≠ 0 := by
        intro h
        rw [h,Nat.cast_zero,mul_zero] at hs
        exact (mul_pos hd hn).not_ge hs
      simp [hw,zero_pow hpos,hd.le]
    apply sparse_error hk hd hk' (pow_le_one₀ (by positivity) ((div_le_one hp).mpr hxy.le))
    have hf : 0 ≤ f := Nat.floor_pos.mp (Nat.one_le_iff_ne_zero.mpr hw) |>.trans' zero_le_one
    have hl := (le_div_iff₀ ht).mp (Nat.floor_le hf)
    have hpow : (y/x)^w * (2*U/δ) ≤ n := by
      apply (Real.log_le_log_iff (by positivity) hn).mp
      rw [log_mul (by positivity) (by positivity),log_pow]
      exact le_sub_iff_add_le.mp hl
    have hmul := (div_le_iff₀ hd).mp (by rwa [← mul_div_assoc] at hpow :
      (y/x)^w * (2*U) / δ ≤ n)
    rw [show x/y = (y/x)⁻¹ from by simp,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  · have hl : f < w + (1:ℝ) := Nat.lt_floor_add_one f
    have hs' := mul_le_mul_of_nonneg_right hl.le he.le
    rw [slope]
    apply (le_of_eq_of_le _ hs')
    unfold f
    ring

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
