import MettapediaNS.CIVCubicEntropy
import MettapediaNS.CIVPositivePartTime

/-!
# Cubic excess along the actual weak evolution

The time chain rule below permits arbitrary crossings of the comparison
barrier. Its actual weak-PDE consumer reuses the compatible representative
and the identified time derivative. No energy inequality is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCubicTime

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVCubicEntropy CIVPartialDiffusion CIVWeakTimeEquation CIVCommonTimeRepresentative
open scoped Topology NNReal ContDiff Convolution

private theorem positive_cube_absolutelyContinuous {C : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith C f) (s t : ℝ) :
    AbsolutelyContinuousOnInterval (fun u => (max (f u) 0) ^ 3) s t := by
  have hv : AbsolutelyContinuousOnInterval (fun u => max (f u) 0) s t :=
    (hf.max_const 0).lipschitzOnWith.absolutelyContinuousOnInterval
  convert (hv.fun_mul hv).fun_mul hv using 1
  funext u
  ring

/-- The cubic excess rate is integrable on every interior time interval. -/
theorem positive_cube_rate_intervalIntegrable
    {a b : ℝ} {C : ℝ≥0} {f g : ℝ → ℝ}
    (hf : LipschitzWith C f)
    (hd : ∀ᵐ u ∂volume.restrict (Ioo a b), HasDerivAt f (g u) u)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun u => 3 * (max (f u) 0) ^ 2 * g u) volume s t := by
  have hgd : ∀ᵐ u, u ∈ Icc a b → HasDerivAt f (g u) u := by
    rw [restrict_Ioo_eq_restrict_Icc] at hd
    exact (ae_restrict_iff' measurableSet_Icc).mp hd
  apply (positive_cube_absolutelyContinuous hf s t).intervalIntegrable_deriv.congr_ae
  filter_upwards [ae_restrict_of_ae hgd, ae_restrict_mem measurableSet_uIoc] with u hu huI
  have hfu := hu (uIcc_subset_Icc hs ht (uIoc_subset_uIcc huI))
  simpa [Function.comp_def] using! ((hasDerivAt_positive_cube (f u)).comp u hfu).deriv

/-- An exact integrated chain rule with the actual time velocity. -/
theorem positive_cube_increment
    {a b : ℝ} {C : ℝ≥0} {f g : ℝ → ℝ}
    (hf : LipschitzWith C f)
    (hd : ∀ᵐ u ∂volume.restrict (Ioo a b), HasDerivAt f (g u) u)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (max (f t) 0) ^ 3 - (max (f s) 0) ^ 3 =
      ∫ u in s..t, 3 * (max (f u) 0) ^ 2 * g u := by
  have hgd : ∀ᵐ u, u ∈ Icc a b → HasDerivAt f (g u) u := by
    rw [restrict_Ioo_eq_restrict_Icc] at hd
    exact (ae_restrict_iff' measurableSet_Icc).mp hd
  rw [← (positive_cube_absolutelyContinuous hf s t).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hgd] with u hu huI
  have hfu := hu (uIcc_subset_Icc hs ht (uIoc_subset_uIcc huI))
  simpa [Function.comp_def] using! ((hasDerivAt_positive_cube (f u)).comp u hfu).deriv

/-- The affine barrier contributes its full time speed to the cubic rate. -/
theorem affine_barrier_increment
    {a b : ℝ} {C : ℝ≥0} {f g : ℝ → ℝ}
    (hf : LipschitzWith C f)
    (hd : ∀ᵐ u ∂volume.restrict (Ioo a b), HasDerivAt f (g u) u)
    (c d : ℝ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (max (f t - (c * t + d)) 0) ^ 3 - (max (f s - (c * s + d)) 0) ^ 3 =
      ∫ u in s..t, 3 * (max (f u - (c * u + d)) 0) ^ 2 * (g u - c) := by
  have hbar : LipschitzWith ‖c‖₊ (fun u : ℝ => c * u + d) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
      coe_nnnorm, Real.norm_eq_abs]
    exact le_rfl
  apply positive_cube_increment (hf.sub hbar) ?_ hs ht
  filter_upwards [hd] with u hu
  have hbarD : HasDerivAt (fun z : ℝ => c * z + d) c u := by
    simpa only [mul_one, id_eq] using!
      (((hasDerivAt_id u).const_mul c).add_const d)
  exact hu.fun_sub hbarD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The distributional PDE constructs one compatible field satisfying
the cubic time identity at every spatial observation. The derivative's
exceptional set is not asserted to be common to all spatial points. -/
theorem weak_solution_has_cubic_time_identity
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {η : E → ℝ} {M L D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hBc : ∀ t, Continuous (B t))
    (hqloc : ∀ t, LocallyIntegrable (q t) μ)
    (hqd : ∀ t, LocallyIntegrable (fun y => q t y * d t y) μ)
    (hBb : ∀ t y, ‖B t y‖ ≤ L) (hdb : ∀ t y, |d t y| ≤ D)
    (hqb : ∀ t y, |q t y| ≤ M)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ C A : ℝ≥0, ∃ F : ℝ → E → ℝ,
      (∀ x, LipschitzWith C (fun t => F t x)) ∧
      LipschitzOnWith (C + A) (uncurry F) (Icc a b ×ˢ univ) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
        (q t ⋆[lsmul ℝ ℝ, μ] η) x = F t x) ∧
      ∀ x c e, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        (max (F t x - (c * t + e)) 0) ^ 3 - (max (F s x - (c * s + e)) 0) ^ 3 =
          ∫ u in s..t, 3 * (max (F u x - (c * u + e)) 0) ^ 2 *
            (partialLaplacian V (q u ⋆[lsmul ℝ ℝ, μ] η) x -
              CIVTransportCommutator.smoothedTransport (μ := μ) (B u) (d u) η (q u) x - c) := by
  obtain ⟨C, A, F, hFt, hFjoint, he, hd⟩ :=
    spatial_convolution_has_identified_evolution hab hδ hweak hBm hdm hqm hBc
      hqloc hqd hBb hdb hqb hη hc
  refine ⟨C, A, F, hFt, hFjoint, he, ?_⟩
  intro x c e s hs t ht
  exact affine_barrier_increment (hFt x) (hd x).2 c e hs ht

end Mettapedia.FluidDynamics.NavierStokes.CIVCubicTime
