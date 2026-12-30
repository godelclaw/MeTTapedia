import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleRoom

/-!
# Logarithmic capacity of the full outer tuple
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem log_rate (b : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => log (side b a x) / log x) atTop (𝓝 1) := by
  have hh := ((side_rate b ha).log ha.ne').div_atTop Real.tendsto_log_atTop
  have he : Tendsto (fun x : ℝ => log ((side b a x:ℝ)/x) / log x + 1)
      atTop (𝓝 1) := by simpa using hh.add_const (1:ℝ)
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx' : 0 < x := by linarith
  have hs : 0 < (side b a x:ℝ) := by exact_mod_cast NeZero.pos (side b a x)
  rw [Real.log_div hs.ne' hx'.ne',sub_div,div_self (Real.log_pos hx).ne',sub_add_cancel]

theorem gain_rate (b r l : ℕ) (ε : ℝ) (hp : 0 < p) (hX : 0 < X) :
    Tendsto (fun x : ℝ =>
      ((r:ℝ)*l)*(1-ε)*side b (X/p) x * log (side b (X/p) x) / (x*log x))
      atTop (𝓝 (gain p l r X ε)) := by
  have ha : 0 < X/p := by positivity
  have he := ((side_rate b ha).const_mul ((r:ℝ)*l*(1-ε))).mul (log_rate b ha)
  simp only [mul_one] at he
  refine he.congr' (Eventually.of_forall fun x => ?_)
  dsimp only
  ring

theorem sufficient_count {A : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hx : 1 < ratio n u)
    (hi : intensity n u < ((r:ℝ)*l)*(1-ε)*s*log s / (ratio n u*log (ratio n u)))
    (hm : (1-ε)*s*log s ≤ log A) :
    group p n ≤ A^(r*l) := by
  have hp' : 0 < ratio n u*log (ratio n u) := mul_pos (by linarith) (Real.log_pos hx)
  rw [intensity,div_lt_div_iff_of_pos_right hp'] at hi
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have he : log n < log ((A:ℝ)^(r*l)) := by
    rw [Real.log_pow,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (r:ℝ)*l)]
  have hh : (A:ℝ)^(r*l) ≠ 0 := by
    intro hz
    rw [hz,Real.log_zero] at he
    exact (Real.log_pos hn').not_ge he.le
  have : (n:ℝ) < (A:ℝ)^(r*l) :=
    (Real.log_lt_log_iff (by linarith) (lt_of_le_of_ne (by positivity) hh.symm)).mp he
  exact (group_small hp n).trans (by exact_mod_cast this.le)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
