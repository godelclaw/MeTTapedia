import MettapediaNS.CIVSwirlSource
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The swirl source in the lifted space-time equation

In the finite-axis limit of Constantin--Ignatova--Vicol,
arXiv:2609.20803v2, the potential-vorticity source is the axial derivative
of `S² / R²`. The four-dimensional radial lift is essential: its volume
factor `R³` makes the source locally integrable even without a uniform
bound on `S / R`. Mathlib's Haar polar integration identifies its actual
spatial integral with the radial integral in `CIVSwirlSource`.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLiftedSwirlSource

open Set Filter MeasureTheory Metric Function
open CIVSwirlSource
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Actual radial lift of the quadratic swirl source. The assigned value
on the null axis does not affect its weak pairing. -/
def liftedSource (S : ℝ → ℝ) (x : E) : ℝ := (S ‖x‖ / ‖x‖) ^ 2

/-- The four-dimensional density cancels the apparent singularity in
the radial integral, including its null endpoint. -/
private theorem radial_density (S : ℝ → ℝ) (r : ℝ) :
    r ^ 3 * (S r / r) ^ 2 = S r ^ 2 * r := by
  rw [mul_comm, lifted_source_density]

/-- Local integrability of the actual lifted source follows from a
continuous swirl profile; boundedness of `S / R` is unnecessary. -/
theorem integrableOn_liftedSource (hdim : Module.finrank ℝ E = 4)
    {S : ℝ → ℝ} (hS : Continuous S) (L : ℝ) :
    IntegrableOn (liftedSource (E := E) S) (ball 0 L) μ := by
  change IntegrableOn (fun x : E => (S ‖x‖ / ‖x‖) ^ 2) (ball 0 L) μ
  apply (integrableOn_fun_norm_addHaar μ (f := fun r => (S r / r) ^ 2) (r := L)).2
  simp only [hdim, Nat.reduceSub, smul_eq_mul]
  simp_rw [radial_density]
  exact ((hS.pow 2).mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- The exact lifted integral, with the Haar normalization retained.
For ordinary four-dimensional volume the coefficient is the area of
the unit three-sphere. -/
theorem integral_liftedSource (hdim : Module.finrank ℝ E = 4)
    (S : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ x in ball (0 : E) L, liftedSource S x ∂μ) =
      (4 * μ.real (ball (0 : E) 1)) * (∫ r in (0 : ℝ)..L, S r ^ 2 * r) := by
  let f : ℝ → ℝ := fun r => (S r / r) ^ 2
  have he : (ball (0 : E) L).indicator (liftedSource S) =
      fun x => (Iio L).indicator f ‖x‖ := by
    funext x
    simp [indicator, mem_ball, dist_zero_right, liftedSource, f]
  rw [← integral_indicator measurableSet_ball, he, integral_fun_norm_addHaar μ, hdim]
  simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  have hr : (fun r : ℝ => r ^ 3 * (Iio L).indicator f r) =
      (Iio L).indicator (fun r => S r ^ 2 * r) := by
    funext r
    by_cases hh : r < L
    · simp only [indicator_of_mem (show r ∈ Iio L from hh), f, radial_density]
    · simp only [indicator_of_notMem (show r ∉ Iio L from hh), mul_zero]
  rw [hr, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  simp only [Iio_inter_Ioi]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL]
  ring

/-- Velocity and circulation bounds pay the full lifted source, not
only its values away from the axis. -/
theorem integral_liftedSource_le (hdim : Module.finrank ℝ E = 4)
    {S : ℝ → ℝ} {K D L : ℝ} (hS : Continuous S)
    (hK : 0 < K) (hD : 0 < D) (hL : 0 ≤ L)
    (hvel : ∀ r ∈ Icc 0 L, |S r| ≤ K)
    (hcirc : ∀ r ∈ Icc 0 L, |r * S r| ≤ D) :
    (∫ x in ball (0 : E) L, liftedSource S x ∂μ) ≤
      (4 * μ.real (ball (0 : E) 1)) *
        (D ^ 2 * (1 / 2 + max 0 (Real.log (L * K / D)))) := by
  rw [integral_liftedSource hdim S hL]
  exact mul_le_mul_of_nonneg_left (radial_source_integral_le hS hK hD hL hvel hcirc)
    (mul_nonneg (by norm_num) (measureReal_nonneg))

/-- Any assigned axis value gives the same source almost everywhere. -/
theorem liftedSource_ae_eq {S : ℝ → ℝ} {F : E → ℝ}
    (he : ∀ x : E, x ≠ 0 → F x = liftedSource S x) :
    F =ᵐ[μ] liftedSource S := by
  filter_upwards [μ.ae_ne 0] with x hx
  exact he x hx

/-- Without circulation decay, the fixed profile `S(R) = R` has unit
source off the axis. This tests the source estimate, not an NS history. -/
theorem integral_liftedSource_linear (L : ℝ) :
    (∫ x in ball (0 : E) L, liftedSource (fun r => r) x ∂μ) =
      μ.real (ball (0 : E) L) := by
  have he : liftedSource (fun r => r) =ᵐ[μ.restrict (ball (0 : E) L)]
      fun _ => (1 : ℝ) := by
    filter_upwards [ae_restrict_of_ae (μ.ae_ne 0)] with x hx
    simp [liftedSource, norm_ne_zero_iff.mpr hx]
  rw [integral_congr_ae he]
  simp

/-- The fixed source has positive mass on every ball of positive radius;
bounded profiles alone cannot imply vanishing of the lifted source. -/
theorem integral_liftedSource_linear_pos {L : ℝ} (hL : 0 < L) :
    0 < ∫ x in ball (0 : E) L, liftedSource (fun r => r) x ∂μ := by
  rw [integral_liftedSource_linear]
  exact ENNReal.toReal_pos (measure_ball_pos μ 0 hL).ne' measure_ball_lt_top.ne

variable {A : Type*} [MeasurableSpace A] {ρ : Measure A} [IsFiniteMeasure ρ]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Joint measurable profiles give the actual measurable lifted source. -/
theorem measurable_liftedSource {S : A → ℝ → ℝ}
    (hS : Measurable (uncurry S)) :
    Measurable (fun p : A × E => liftedSource (S p.1) p.2) := by
  exact ((hS.comp (measurable_fst.prodMk measurable_snd.norm)).div
    measurable_snd.norm).pow_const 2

/-- Uniform profile bounds on a finite parameter cylinder imply
integrability of the full lifted source, including the axis. -/
theorem integrable_cylinder_source (hdim : Module.finrank ℝ E = 4)
    {S : A → ℝ → ℝ} {K D L : ℝ} (hSm : Measurable (uncurry S))
    (hK : 0 < K) (hD : 0 < D) (hL : 0 ≤ L)
    (hb : ∀ᵐ a ∂ρ, Continuous (S a) ∧
      (∀ r ∈ Icc 0 L, |S a r| ≤ K) ∧ (∀ r ∈ Icc 0 L, |r * S a r| ≤ D)) :
    Integrable (fun p : A × E => liftedSource (S p.1) p.2)
      (ρ.prod (μ.restrict (ball 0 L))) := by
  have hm : AEStronglyMeasurable (fun p : A × E => liftedSource (S p.1) p.2)
      (ρ.prod (μ.restrict (ball 0 L))) :=
    (measurable_liftedSource (E := E) hSm).aestronglyMeasurable
  apply (integrable_prod_iff hm).2
  refine ⟨hb.mono (fun a ha => integrableOn_liftedSource hdim ha.1 L), ?_⟩
  apply (integrable_const ((4 * μ.real (ball (0 : E) 1)) *
    (D ^ 2 * (1 / 2 + max 0 (Real.log (L * K / D)))))).mono'
      hm.norm.integral_prod_right'
  filter_upwards [hb] with a ha
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hn : (fun x : E => ‖liftedSource (S a) x‖) = liftedSource (S a) := by
    funext x
    exact Real.norm_of_nonneg (sq_nonneg _)
  rw [hn]
  exact integral_liftedSource_le hdim ha.1 hK hD hL ha.2.1 ha.2.2

/-- The axial/time measure multiplies the explicit spatial source price.
The profile hypotheses need hold only almost everywhere in those parameters. -/
theorem integral_cylinder_source_le (hdim : Module.finrank ℝ E = 4)
    {S : A → ℝ → ℝ} {K D L : ℝ} (hSm : Measurable (uncurry S))
    (hK : 0 < K) (hD : 0 < D) (hL : 0 ≤ L)
    (hb : ∀ᵐ a ∂ρ, Continuous (S a) ∧
      (∀ r ∈ Icc 0 L, |S a r| ≤ K) ∧ (∀ r ∈ Icc 0 L, |r * S a r| ≤ D)) :
    (∫ p : A × E, liftedSource (S p.1) p.2 ∂ρ.prod (μ.restrict (ball 0 L))) ≤
      ρ.real univ * ((4 * μ.real (ball (0 : E) 1)) *
        (D ^ 2 * (1 / 2 + max 0 (Real.log (L * K / D))))) := by
  have hi := integrable_cylinder_source (μ := μ) (ρ := ρ) hdim hSm hK hD hL hb
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ _a : A, (4 * μ.real (ball (0 : E) 1)) *
        (D ^ 2 * (1 / 2 + max 0 (Real.log (L * K / D)))) ∂ρ := by
      apply integral_mono_ae hi.integral_prod_left (integrable_const _)
      filter_upwards [hb] with a ha
      exact integral_liftedSource_le hdim ha.1 hK hD hL ha.2.1 ha.2.2
    _ = _ := by simp

/-- Full lifted local L1 convergence under the polynomial profile bounds
of CIV Remark 5.2. The profiles may grow with any polynomial exponent;
positive circulation decay controls the source. -/
theorem cylinder_source_tendsto_zero (hdim : Module.finrank ℝ E = 4)
    {S : ℕ → A → ℝ → ℝ} {ε : ℕ → ℝ} {K D L h p : ℝ}
    (hSm : ∀ n, Measurable (uncurry (S n)))
    (hε : Tendsto ε atTop (𝓝[>] 0))
    (hK : 0 < K) (hD : 0 < D) (hL : 0 < L) (hh : 0 < h)
    (hb : ∀ᶠ n in atTop, ∀ᵐ a ∂ρ, Continuous (S n a) ∧
      (∀ r ∈ Icc 0 L, |S n a r| ≤ K * (ε n) ^ p) ∧
      (∀ r ∈ Icc 0 L, |r * S n a r| ≤ D * (ε n) ^ h)) :
    Tendsto (fun n => ∫ y : A × E, ‖liftedSource (S n y.1) y.2‖
      ∂ρ.prod (μ.restrict (ball 0 L))) atTop (𝓝 0) := by
  have hprice := ((scaled_radial_price_tendsto_zero (p := p) hK hD hL hh).comp hε).const_mul
    (ρ.real univ * (4 * μ.real (ball (0 : E) 1)))
  simp only [mul_zero] at hprice
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _))
    ?_ hprice
  filter_upwards [hb, hε.eventually self_mem_nhdsWithin] with n hn hnpos
  have he : (fun y : A × E => ‖liftedSource (S n y.1) y.2‖) =
      (fun y : A × E => liftedSource (S n y.1) y.2) := by
    funext y
    exact Real.norm_of_nonneg (sq_nonneg _)
  rw [he]
  simpa only [mul_assoc, Function.comp_apply] using integral_cylinder_source_le hdim (hSm n)
    (mul_pos hK (Real.rpow_pos_of_pos hnpos p))
    (mul_pos hD (Real.rpow_pos_of_pos hnpos h)) hL.le hn

end Mettapedia.FluidDynamics.NavierStokes.CIVLiftedSwirlSource
