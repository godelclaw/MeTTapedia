module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Harnack's inequality on a disk

The real part of the Herglotz–Riesz kernel compares the Poisson integral at
an interior point with the circle average at the center. Only the boundary
values need to be nonnegative.
-/

public section

open Complex InnerProductSpace Metric Real

namespace Mettapedia.Analysis

/-- Upper Harnack bound on a disk, assuming nonnegativity on the boundary. -/
theorem harmonic_le_mul_center {g : ℂ → ℝ} {c z : ℂ} {r : ℝ}
    (hg : HarmonicContOnCl g (ball c r)) (hpos : ∀ w ∈ sphere c r, 0 ≤ g w)
    (hz : z ∈ ball c r) :
    g z ≤ (r + ‖z - c‖) / (r - ‖z - c‖) * g c := by
  let A := (r + ‖z - c‖) / (r - ‖z - c‖)
  have hr := abs_of_pos (pos_of_mem_ball hz)
  have hk : ContinuousOn (re ∘ herglotzRieszKernel c z) (sphere c r) := by
    have hne : ∀ w ∈ sphere c r, w - c - (z - c) ≠ 0 := by
      intro w hw he
      have hwz := sub_left_inj.mp (sub_eq_zero.mp he)
      exact Set.disjoint_left.mp sphere_disjoint_ball hw (hwz.symm ▸ hz)
    rw [herglotzRieszKernel_fun_def]
    fun_prop
  have hc := hg.continuousOn_ball.mono sphere_subset_closedBall
  have hm : circleAverage g c r = g c :=
    InnerProductSpace.HarmonicContOnCl.circleAverage_eq (by rwa [hr])
  calc
    g z = circleAverage ((re ∘ herglotzRieszKernel c z) • g) c r :=
      (hg.circleAverage_re_herglotzRieszKernel_smul hz).symm
    _ ≤ circleAverage (fun w => A • g w) c r := by
      apply circleAverage_mono
      · apply ContinuousOn.circleIntegrable'
        rw [hr]
        exact hk.smul hc
      · apply ContinuousOn.circleIntegrable'
        rw [hr]
        exact ContinuousOn.fun_smul continuousOn_const hc
      · intro w hw
        rw [hr] at hw
        change (herglotzRieszKernel c z w).re * g w ≤ A * g w
        rw [herglotzRieszKernel_def]
        exact mul_le_mul_of_nonneg_right (re_herglotzRieszKernel_le hw hz) (hpos w hw)
    _ = A * g c := by rw [circleAverage_fun_smul, hm, smul_eq_mul]

/-- Uniform Harnack bound on a concentric subdisk of relative radius `ρ`.
The cross-multiplied form also compares deficits from a boundary maximum. -/
theorem harmonic_le_mul_center_of_norm_le {g : ℂ → ℝ} {c z : ℂ} {r ρ : ℝ}
    (hr : 0 < r) (hρ : ρ < 1)
    (hg : HarmonicContOnCl g (ball c r)) (hpos : ∀ w ∈ sphere c r, 0 ≤ g w)
    (hz : ‖z - c‖ ≤ ρ * r) :
    (1 - ρ) * g z ≤ (1 + ρ) * g c := by
  have hz' : z ∈ ball c r := mem_ball_iff_norm.mpr
    (hz.trans_lt (mul_lt_of_lt_one_left hr hρ))
  have hc : 0 ≤ g c := by
    have hm : circleAverage g c r = g c :=
      InnerProductSpace.HarmonicContOnCl.circleAverage_eq (by rwa [abs_of_pos hr])
    rw [← hm]
    exact circleAverage_nonneg_of_nonneg (by rwa [abs_of_pos hr])
  have ha : (r + ‖z - c‖) / (r - ‖z - c‖) ≤ (1 + ρ) / (1 - ρ) := by
    apply (div_le_div_iff₀ (sub_pos.mpr (mem_ball_iff_norm.mp hz')) (sub_pos.mpr hρ)).mpr
    linarith only [hz]
  have h := (harmonic_le_mul_center hg hpos hz').trans (mul_le_mul_of_nonneg_right ha hc)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hρ), mul_comm (g z)] at h
  exact h

end Mettapedia.Analysis
