import MettapediaNS.CIVCommonTimeRepresentative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Time energy identity for the CIV positive excess

The compatible smoothed field is Lipschitz in time and has the actual
PDE right-hand side as its derivative almost everywhere at each spatial
point. The squared positive part therefore obeys an exact integrated
chain rule, including times when the field meets the barrier.

The proof reuses the fundamental theorem for absolutely continuous
functions. It does not assume differentiability of the positive part
at a crossing, or a simultaneous derivative exceptional set for all
spatial points. Spatial integration by parts remains separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPositivePartTime

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVPartialDiffusion CIVWeakTimeEquation CIVCommonTimeRepresentative
open scoped Topology NNReal ContDiff Convolution

/-- The actual positive-part energy rate is integrable on every interior
subinterval. The supplied velocity is identified almost everywhere. -/
theorem positive_square_rate_intervalIntegrable
    {a b : ℝ} {C : ℝ≥0} {f g : ℝ → ℝ}
    (hf : LipschitzWith C f)
    (hd : ∀ᵐ u ∂volume.restrict (Ioo a b), HasDerivAt f (g u) u)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun u => 2 * max (f u) 0 * g u) volume s t := by
  have hgd : ∀ᵐ u, u ∈ Icc a b → HasDerivAt f (g u) u := by
    rw [restrict_Ioo_eq_restrict_Icc] at hd
    exact (ae_restrict_iff' measurableSet_Icc).mp hd
  have hi : IntervalIntegrable (deriv f) volume s t :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv
  have hig : IntervalIntegrable g volume s t := hi.congr_ae <| by
    filter_upwards [ae_restrict_of_ae hgd, ae_restrict_mem measurableSet_uIoc] with u hu huI
    exact (hu (uIcc_subset_Icc hs ht (uIoc_subset_uIcc huI))).deriv
  simpa only [mul_assoc] using
    (hig.continuousOn_mul (hf.max_const 0).continuous.continuousOn).const_mul 2

/-- The exact time chain rule for squared positive excess. A nonzero
crossing speed is allowed; no derivative of the positive part is assumed. -/
theorem positive_square_increment
    {a b : ℝ} {C : ℝ≥0} {f g : ℝ → ℝ}
    (hf : LipschitzWith C f)
    (hd : ∀ᵐ u ∂volume.restrict (Ioo a b), HasDerivAt f (g u) u)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (max (f t) 0) ^ 2 - (max (f s) 0) ^ 2 =
      ∫ u in s..t, 2 * max (f u) 0 * g u := by
  let v : ℝ → ℝ := fun u => max (f u) 0
  have hv : AbsolutelyContinuousOnInterval v s t :=
    (hf.max_const 0).lipschitzOnWith.absolutelyContinuousOnInterval
  have hgd : ∀ᵐ u, u ∈ Icc a b → HasDerivAt f (g u) u := by
    rw [restrict_Ioo_eq_restrict_Icc] at hd
    exact (ae_restrict_iff' measurableSet_Icc).mp hd
  calc
    _ = ∫ u in s..t, deriv v u * v u + v u * deriv v u := by
      simpa only [v, pow_two] using (hv.integral_deriv_mul_eq_sub hv).symm
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hgd] with u hu huI
      have hfu := hu (uIcc_subset_Icc hs ht (uIoc_subset_uIcc huI))
      by_cases hpos : 0 < f u
      · have he : v =ᶠ[𝓝 u] f := by
          filter_upwards [hfu.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with z hz
          exact max_eq_left (le_of_lt hz)
        have hvd : HasDerivAt v (g u) u := hfu.congr_of_eventuallyEq he
        rw [hvd.deriv]
        dsimp [v]
        ring
      · have hz : v u = 0 := max_eq_right (le_of_not_gt hpos)
        change deriv v u * v u + v u * deriv v u = 2 * v u * g u
        simp [hz]

/-- Subtracting an affine barrier retains its complete time speed in the
exact energy identity. This is the time dependence of the CIV barrier. -/
theorem affine_barrier_increment
    {a b : ℝ} {C : ℝ≥0} {f g : ℝ → ℝ}
    (hf : LipschitzWith C f)
    (hd : ∀ᵐ u ∂volume.restrict (Ioo a b), HasDerivAt f (g u) u)
    (c d : ℝ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (max (f t - (c * t + d)) 0) ^ 2 - (max (f s - (c * s + d)) 0) ^ 2 =
      ∫ u in s..t, 2 * max (f u - (c * u + d)) 0 * (g u - c) := by
  have hbar : LipschitzWith ‖c‖₊ (fun u : ℝ => c * u + d) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
      coe_nnnorm, Real.norm_eq_abs]
    exact le_rfl
  apply positive_square_increment (hf.sub hbar) ?_ hs ht
  filter_upwards [hd] with u hu
  have hbarD : HasDerivAt (fun z : ℝ => c * z + d) c u := by
    simpa only [mul_one, id_eq] using!
      (((hasDerivAt_id u).const_mul c).add_const d)
  exact hu.fun_sub hbarD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The actual distributional equation supplies the time-energy identity
for one compatible field and every spatial observation and affine barrier.
No time chain rule or energy identity is assumed on the weak solution. -/
theorem weak_solution_has_excess_time_identity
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
        (max (F t x - (c * t + e)) 0) ^ 2 - (max (F s x - (c * s + e)) 0) ^ 2 =
          ∫ u in s..t, 2 * max (F u x - (c * u + e)) 0 *
            (partialLaplacian V (q u ⋆[lsmul ℝ ℝ, μ] η) x -
              CIVTransportCommutator.smoothedTransport (μ := μ) (B u) (d u) η (q u) x - c) := by
  obtain ⟨C, A, F, hFt, hFjoint, he, hd⟩ :=
    spatial_convolution_has_identified_evolution hab hδ hweak hBm hdm hqm hBc
      hqloc hqd hBb hdb hqb hη hc
  refine ⟨C, A, F, hFt, hFjoint, he, ?_⟩
  intro x c e s hs t ht
  exact affine_barrier_increment (hFt x) (hd x).2 c e hs ht

end Mettapedia.FluidDynamics.NavierStokes.CIVPositivePartTime
