import MettapediaNS.CIVCommonTimeRepresentative

/-!
# Initial bounds and support for the CIV comparison energy

Normalized smoothing preserves an essential bound, including the sharp
bound at the selected initial time. The compatible time representative
inherits the uniform bound at every time of its closed interval. A
coercive growing barrier then gives compact spatial support of the
positive excess, with one radius valid throughout a forward interval.

These are inputs to the energy comparison in Constantin--Ignatova--Vicol,
arXiv:2609.20803v2, Lemma 3.3. They do not assume or prove that comparison.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVComparisonTrace

open Set Filter Function MeasureTheory ContinuousLinearMap Metric
open CIVMollifier
open scoped Topology Convolution

/-- A bound holding almost everywhere extends to a continuous time
representative on a nondegenerate closed interval, including its endpoints. -/
theorem continuous_bound_of_ae {a b M : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b))
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b), |F t| ≤ M) :
    ∀ t ∈ Icc a b, |F t| ≤ M := by
  have he : (fun t => max |F t| M) =ᵐ[volume.restrict (Icc a b)] (fun _ => M) :=
    hb.mono fun _ ht => max_eq_right ht
  have hh := Measure.eqOn_Icc_of_ae_eq volume hab.ne he
    (hF.abs.sup continuousOn_const) continuousOn_const
  exact fun t ht => max_eq_right_iff.mp (hh ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Values on a null spatial set cannot inflate the bound of the actual
normalized convolution. All observations obey the same essential bound. -/
theorem normalized_convolution_bound_of_ae (ε : ℝ) (hε : 0 < ε)
    {q : E → ℝ} {M : ℝ} (hq : ∀ᵐ y ∂μ, |q y| ≤ M) (x : E) :
    |(q ⋆[lsmul ℝ ℝ, μ] kernel μ ε hε) x| ≤ M := by
  have hi : Integrable (kernel μ ε hε) μ :=
    (kernel_smooth ε hε).continuous.integrable_of_hasCompactSupport
      (bump ε hε).hasCompactSupport_normed
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  calc
    _ ≤ ∫ y, |q y * kernel μ ε hε (x - y)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y => q y * kernel μ ε hε (x - y))
    _ ≤ ∫ y, M * kernel μ ε hε (x - y) ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        ((hi.comp_sub_left x).const_mul M)
      filter_upwards [hq] with y hy
      rw [abs_mul, abs_of_nonneg (kernel_nonneg ε hε (x - y))]
      exact mul_le_mul_of_nonneg_right hy (kernel_nonneg ε hε (x - y))
    _ = M := by
      rw [integral_const_mul, integral_sub_left_eq_self, kernel_integral, mul_one]

/-- The almost-everywhere uniform bound transfers through actual
smoothing to the compatible representative at every time and point. -/
theorem representative_uniform_bound (ε : ℝ) (hε : 0 < ε)
    {a b M : ℝ} (hab : a < b) {q F : ℝ → E → ℝ}
    (hF : ∀ x, ContinuousOn (fun t => F t x) (Icc a b))
    (hq : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᵐ y ∂μ, |q t y| ≤ M)
    (he : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
      (q t ⋆[lsmul ℝ ℝ, μ] kernel μ ε hε) x = F t x) :
    ∀ t ∈ Icc a b, ∀ x, |F t x| ≤ M := by
  intro t ht x
  apply continuous_bound_of_ae hab (hF x) ?_ t ht
  filter_upwards [hq, he] with s hqs hes
  rw [← hes x]
  exact normalized_convolution_bound_of_ae ε hε hqs x

/-- At a common good initial time, the sharp essential initial bound
makes the positive excess vanish. No later-time bound replaces it. -/
theorem initial_excess_eq_zero (ε : ℝ) (hε : 0 < ε)
    {q F : ℝ → E → ℝ} {t₀ M σ : ℝ} {φ : E → ℝ}
    (hσ : 0 ≤ σ) (hφ : ∀ x, 0 ≤ φ x)
    (hq : ∀ᵐ y ∂μ, |q t₀ y| ≤ M)
    (he : ∀ x, (q t₀ ⋆[lsmul ℝ ℝ, μ] kernel μ ε hε) x = F t₀ x) :
    ∀ x, max (F t₀ x - (M + σ * φ x)) 0 = 0 := by
  intro x
  have hb := normalized_convolution_bound_of_ae ε hε hq x
  rw [he x] at hb
  apply max_eq_right
  linarith [le_abs_self (F t₀ x), mul_nonneg hσ (hφ x)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The support radius does not depend on the forward time. -/
theorem excess_support_subset
    {F φ : E → ℝ} {M U σ K t₀ t : ℝ}
    (hM : 0 ≤ M) (hσ : 0 < σ) (hK : 0 ≤ K) (ht : t₀ ≤ t)
    (hF : ∀ x, F x ≤ U) (hφ : ∀ x, ‖x‖ ≤ φ x) :
    support (fun x => max (F x - (M + σ * (φ x + K * (t - t₀)))) 0) ⊆
      closedBall (0 : E) (U / σ) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra hn
  have hout : U < σ * ‖x‖ := by
    have h := (div_lt_iff₀ hσ).mp (lt_of_not_ge hn)
    nlinarith
  have hbar : F x - (M + σ * (φ x + K * (t - t₀))) ≤ 0 := by
    have htime := mul_nonneg hK (sub_nonneg.mpr ht)
    have hspace := mul_le_mul_of_nonneg_left (hφ x) hσ.le
    nlinarith [hF x]
  exact hx (max_eq_right hbar)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A single spatial radius controls the support of the positive excess
at every forward time. The barrier's differential inequality is separate. -/
theorem excess_hasCompactSupport
    {F φ : E → ℝ} {M U σ K t₀ t : ℝ}
    (hM : 0 ≤ M) (hσ : 0 < σ) (hK : 0 ≤ K) (ht : t₀ ≤ t)
    (hF : ∀ x, F x ≤ U) (hφ : ∀ x, ‖x‖ ≤ φ x) :
    HasCompactSupport (fun x => max (F x - (M + σ * (φ x + K * (t - t₀)))) 0) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (U / σ))
    (excess_support_subset hM hσ hK ht hF hφ)

end Mettapedia.FluidDynamics.NavierStokes.CIVComparisonTrace
