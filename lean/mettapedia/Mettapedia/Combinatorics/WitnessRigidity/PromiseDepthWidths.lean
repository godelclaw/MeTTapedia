import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthCutoff
import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthExistence

/-!
# Exact rounding of the monotone fan-ins
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {m k w n : ℕ} {ε η x y z : ℝ}

def columns (n : ℕ) := 2*n+2

theorem enough (n : ℕ) : 2^n * (1+columns n) < 2^columns n := by
  rw [columns,show 2*n+2 = n+(n+2) by omega,pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+2 = n+2+1 by omega,pow_succ]
    omega

theorem width_choice (hx : 0 < x) (hxy : x < y) (hy : y < 1) (hk : 0 < k) :
    ∃ (w m : ℕ), 0 < m ∧ 2*(m:ℝ)*k*x^w ≤ 1 ∧ 1 ≤ (m:ℝ)*y^w ∧
      log (m:ℝ) ≤ log 2 + slope x y * log (8*k) + log (1/y) := by
  have hp := hx.trans hxy
  have hq := (one_lt_div hx).mpr hxy
  have ht := log_pos hq
  have he := (one_lt_div hp).mpr hy
  have hc : (1:ℝ) ≤ k := by exact_mod_cast hk
  let f := log (8*k) / log (y/x)
  have hf : 0 ≤ f := div_nonneg (log_nonneg (by linarith)) ht.le
  let w := ⌈f⌉₊
  let m := ⌈(1/y)^w⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have h₁ : (1/y)^w ≤ m := Nat.le_ceil _
  have h₂ : (m:ℝ) ≤ 2*(1/y)^w := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1/y)^w)
    dsimp [m]
    linarith only [hh,one_le_pow₀ he.le (n := w)]
  have hw : (8:ℝ)*k ≤ (y/x)^w := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ ht).mp (Nat.le_ceil _)
  refine ⟨w,m,hm,?_,?_,?_⟩
  · have hh : 4*(1/y)^w*k*x^w ≤ 1 := by
      rw [div_pow,one_pow]
      rw [div_pow] at hw
      have hh := (le_div_iff₀ (by positivity)).mp hw
      field_simp
      linarith only [hh,show (0:ℝ) ≤ k*x^w by positivity]
    exact le_trans (by gcongr ?_ * _ * _; linarith only [h₂]) hh
  · rw [div_pow,one_pow] at h₁
    exact (div_le_iff₀ (by positivity)).mp h₁
  have hh := log_le_log (by positivity) h₂
  rw [log_mul (by positivity) (by positivity),log_pow] at hh
  have hl : (w:ℝ) < f+1 := Nat.ceil_lt_add_one hf
  have hfl : f*log (1/y) = slope x y * log (8*k) := by unfold f slope;ring
  linarith only [hh,hfl,mul_le_mul_of_nonneg_right hl.le (log_pos he).le]

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
