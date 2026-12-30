import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderScales

/-!
# Sharp logarithmic exponent of the worst odd correction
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

theorem peak_ratio :
    Tendsto (fun M => log (peak M) / level M) atTop (𝓝 (log 2)) := by
  apply interpolate (g := fun M => log (peak M)) peak_tower
  filter_upwards [eventually_ge_atTop 8] with i hi j hij
  have hp := lt_of_lt_of_le (defect_pos (by decide : 0 < 2) 2)
    (le_peak (by decide) (by decide) (show 2*2*2 ≤ i from hi))
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (mono hij))

theorem log_ratio_level :
    Tendsto (fun M : ℕ => log (log M) / level M) atTop (𝓝 (log 2)) := by
  apply interpolate (g := fun M : ℕ => log (log M)) log_tower
  filter_upwards [eventually_gt_atTop 1] with i hi j hij
  exact Real.log_le_log (Real.log_pos (by exact_mod_cast hi))
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr hij))

/-- The maximum correction over integers t,H ≥ 2 with 2tH ≤ M is
(log M)^(1+o(1)), with a limit over all M. -/
theorem sharp : Tendsto (fun M : ℕ => log (peak M) / log (log M)) atTop (𝓝 1) := by
  have h := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have ht := peak_ratio.div log_ratio_level h
  rw [div_self h] at ht
  refine ht.congr' ?_
  filter_upwards [level_large.eventually (eventually_gt_atTop 0)] with M hM
  exact div_div_div_cancel_right₀ (by positivity : (level M:ℝ) ≠ 0) _ _

end Growth

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
