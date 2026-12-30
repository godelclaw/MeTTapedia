import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLogScale

/-!
# Matching growth at double powers of two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

namespace Growth

open Sieve Filter Topology Real

theorem left_log (hm : 7 ≤ low m) :
    (low m:ℝ)/m * log 2 ≤ log (peak (tower m))/m := by
  have hh : (2:ℝ)^low m ≤ peak (tower m) := by exact_mod_cast (bounds hm).1
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hl
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hl (by positivity)

theorem right_log (hm : 7 ≤ low m) :
    log (peak (tower m))/m ≤ log (width (16*reach m)) / m + (reach m:ℝ)/m * log 2 := by
  have he : 0 < peak (tower m) := lt_of_lt_of_le (by positivity) (bounds hm).1
  have hr : 0 < reach m := by unfold low at hm; unfold reach; omega
  have hw := width_pos (by positivity : 0 < 16*reach m)
  have hh : (peak (tower m):ℝ) ≤ width (16*reach m) * (2:ℝ)^reach m := by
    exact_mod_cast (bounds hm).2
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
  rw [div_mul_eq_mul_div,← add_div]
  exact div_le_div_of_nonneg_right hl (by positivity)

theorem peak_tower :
    Tendsto (fun m : ℕ => log (peak (tower m))/m) atTop (𝓝 (log 2)) := by
  have hl := low_ratio.mul_const (log 2)
  have hr := overhead.add (reach_ratio.mul_const (log 2))
  rw [one_mul] at hl
  rw [one_mul,zero_add] at hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    (low_large.mono fun _ h => left_log h) (low_large.mono fun _ h => right_log h)

theorem log_tower :
    Tendsto (fun m : ℕ => log (log (tower m))/m) atTop (𝓝 (log 2)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (log (log 2))).const_add (log 2)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [tower,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) (Real.log_pos (by norm_num)).ne',Real.log_pow,add_div]
  field_simp

end Growth

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
