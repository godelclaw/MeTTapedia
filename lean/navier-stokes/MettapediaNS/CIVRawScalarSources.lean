import MettapediaNS.CIVActualPotentialBounds
import MettapediaNS.CIVScalarAxisLimit

/-!
# Actual scalar sources without radial-energy profiles

Continuous raw-radius lifts suffice for the two compact weak pairings
here. Full component C2 bounds pay the actual potential vorticity, so
axial viscosity disappears with its squared scale. The actual circulation
limit and a first radial derivative pay the quadratic swirl source,
including domination across the axis. Neither result asserts the scalar
PDE or supplies a bound on derivatives of the internally generated force.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarSources

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVPotentialLift (LiftSpace axialDirection)
open CIVAngularEquation CIVAngularSmooth CIVComponentRescaling CIVPartialDiffusion
open CIVRawPotentialVorticity CIVRawCirculationRescaling CIVSwirlAxisBound
open scoped Topology ContDiff NNReal

/-- Signed-radius coefficients are observed at the true lifted radius. -/
def rawLift (f : Profile) (p : ℝ × LiftSpace) : ℝ := f (p.1, (‖p.2.1‖, p.2.2))

theorem rawLift_continuous {f : Profile} (hf : Continuous f) : Continuous (rawLift f) :=
  hf.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).norm.prodMk
    (continuous_snd.comp continuous_snd)))

def axialPairing (v : VelocityField) (ℓ δ c : ℝ) (Φ : ℝ × LiftSpace → ℝ)
    (p : ℝ × LiftSpace) : ℝ :=
  δ ^ 2 * rawLift (normalizedPotential v ℓ δ c) p *
    directional (0, axialDirection) (directional (0, axialDirection) Φ) p

def swirlCoefficient (v : VelocityField) (ℓ δ c : ℝ) : Profile :=
  axisQuotient (scaled ℓ δ c (ℓ * δ) (component v 1))

def swirlPairing (v : VelocityField) (ℓ δ c : ℝ) (Φ : ℝ × LiftSpace → ℝ)
    (p : ℝ × LiftSpace) : ℝ :=
  (rawLift (swirlCoefficient v ℓ δ c) p) ^ 2 * directional (0, axialDirection) Φ p

theorem swirlCoefficient_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) : ContDiff ℝ ∞ (swirlCoefficient v ℓ δ c) := by
  have he : swirlCoefficient v ℓ δ c =
      scaled ℓ δ c ((ℓ * δ) * ℓ) (axisQuotient (component v 1)) :=
    funext (axisQuotient_scaled (CIVMeridianProfiles.component_smooth hv 1) hℓ)
  rw [he]
  exact scaled_smooth (CIVMeridianProfiles.component_quotient_smooth hv hrot 1 (by decide)) _ _ _ _

private theorem mean_equivariant {g : VelocityField} (hg : ContDiff ℝ ∞ g) :
    ∀ p : SpaceTime, ∀ θ,
      meanVelocity g (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (meanVelocity g p) := by
  intro p θ
  exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ p.2

/-- The axial diffusion term of the SAME actual scalar vanishes on
compact sets with its true delta-squared factor. Bounds may hold only
eventually; no equation or higher derivative of q is assumed. -/
theorem axial_pairing_tendsto_zero {G : ℕ → VelocityField} (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (ℓ δ c : ℕ → ℝ) (hδ0 : Tendsto δ atTop (𝓝 0))
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (M : ℝ≥0)
    (hq : ∀ᶠ n in atTop, ∀ p ∈ K,
      |rawLift (normalizedPotential (meanVelocity (G n)) (ℓ n) (δ n) (c n)) p| ≤ M)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    (∀ n, IntegrableOn (axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ) K) ∧
    Tendsto (fun n => ∫ p in K, axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ p)
      atTop (𝓝 0) := by
  let χ := directional (0, axialDirection) (directional (0, axialDirection) Φ)
  have hχ : Continuous χ := (directional_smooth (directional_smooth hΦ _) _).continuous
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  let L := D.toNNReal
  have hb (p : ℝ × LiftSpace) (hp : p ∈ K) : |χ p| ≤ (L : ℝ) := by
    have hn : |χ p| ≤ D := by simpa only [Real.norm_eq_abs] using hD p hp
    exact hn.trans (Real.le_coe_toNNReal D)
  have hi (n : ℕ) : IntegrableOn
      (axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ) K := by
    have hqcont := rawLift_continuous (normalizedPotential_smooth
      (meanVelocity_contDiff (hG n)) (mean_equivariant (hG n)) (ℓ n) (δ n) (c n)).continuous
    exact (((continuous_const.mul hqcont).mul hχ).continuousOn.integrableOn_compact hK)
  have hbound : ∀ᶠ n in atTop,
      ‖∫ p in K, axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ p‖ ≤
        (volume : Measure (ℝ × LiftSpace)).real K * ((δ n ^ 2) * M * L) := by
    filter_upwards [hq] with n hn
    calc
      _ ≤ ∫ _p in K, (δ n ^ 2) * (M : ℝ) * L := by
        apply norm_integral_le_of_norm_le (integrableOn_const hK.measure_ne_top)
        filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
        simp only [axialPairing, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (δ n))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hn p hp) (sq_nonneg _)) (hb p hp)
          (abs_nonneg _) (mul_nonneg (sq_nonneg _) M.coe_nonneg)
      _ = _ := by simp only [setIntegral_const, smul_eq_mul]
  have hprice := (((hδ0.pow 2).mul_const (M : ℝ)).mul_const (L : ℝ)).const_mul
    ((volume : Measure (ℝ × LiftSpace)).real K)
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, mul_zero] at hprice
  exact ⟨hi, squeeze_zero_norm' hbound hprice⟩

/-- Circulation decay and an actual first radial derivative remove the
swirl flux of this SAME family. The null axis is used only inside the
weak integral; its derivative-defined coefficient is retained. -/
theorem swirl_pairing_tendsto_zero {G : ℕ → VelocityField} (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (ℓ δ c : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) {C L : ℝ} (hC : 0 ≤ C)
    (hL : ∀ p ∈ K, ‖p.2.1‖ ≤ L)
    (hderiv : ∀ᶠ n in atTop, ∀ p ∈ K, ∀ ρ ∈ Icc 0 L,
      |directional (spaceDirection 0)
        (scaled (ℓ n) (δ n) (c n) (ℓ n * δ n) (component (meanVelocity (G n)) 1))
          (p.1, (ρ, p.2.2))| ≤ C)
    (hcirc : ∀ p ∈ K, Tendsto (fun n => normalizedCirculation (meanVelocity (G n))
      (ℓ n) (δ n) (c n) (p.1, (‖p.2.1‖, p.2.2))) atTop (𝓝 0))
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    (∀ n, IntegrableOn (swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ) K) ∧
    Tendsto (fun n => ∫ p in K, swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ p)
      atTop (𝓝 0) := by
  let χ := directional (0, axialDirection) Φ
  have hχ : Continuous χ := (directional_smooth hΦ _).continuous
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  let A := D.toNNReal
  have ht (p : ℝ × LiftSpace) (hp : p ∈ K) : |χ p| ≤ (A : ℝ) := by
    have hn : |χ p| ≤ D := by simpa only [Real.norm_eq_abs] using hD p hp
    exact hn.trans (Real.le_coe_toNNReal D)
  have hsmooth (n : ℕ) := swirlCoefficient_smooth (meanVelocity_contDiff (hG n))
    (mean_equivariant (hG n)) (δ := δ n) (c := c n) (ne_of_gt (hℓ n))
  have hi (n : ℕ) : IntegrableOn
      (swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ) K :=
    ((((rawLift_continuous (hsmooth n).continuous).pow 2).mul hχ).continuousOn.integrableOn_compact hK)
  have hb : ∀ᶠ n in atTop, ∀ p ∈ K,
      |rawLift (swirlCoefficient (meanVelocity (G n)) (ℓ n) (δ n) (c n)) p| ≤ C := by
    filter_upwards [hderiv] with n hn p hp
    apply abs_axisQuotient_le ⟨norm_nonneg _, hL p hp⟩ _
      (fun _ _ => (scaled_smooth (CIVMeridianProfiles.component_smooth
        (meanVelocity_contDiff (hG n)) 1) _ _ _ _).differentiable (by simp) _) (hn p hp)
    have hq := CIVMeridianProfiles.horizontal_axis_zero (v := meanVelocity (G n))
      ((ℓ n) ^ 2 * p.1) (c n + ℓ n / δ n * p.2.2) (i := 1) (by decide)
      (mean_equivariant (hG n) ((ℓ n) ^ 2 * p.1,
        _root_.NavierStokes.AxisymmetricResidual.pack 0 0 (c n + ℓ n / δ n * p.2.2)) Real.pi)
    simpa only [scaled, sample, mul_zero, zero_add] using congrArg ((ℓ n * δ n) * ·) hq
  have hpoint : ∀ᵐ p ∂volume.restrict K,
      Tendsto (fun n => swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ p)
        atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae CIVScalarAxisLimit.ae_off_axis] with p hp hpaxis
    have hR : ‖p.2.1‖ ≠ 0 := norm_ne_zero_iff.mpr hpaxis
    have he (n : ℕ) : rawLift (swirlCoefficient (meanVelocity (G n)) (ℓ n) (δ n) (c n)) p =
        normalizedCirculation (meanVelocity (G n)) (ℓ n) (δ n) (c n)
          (p.1, (‖p.2.1‖, p.2.2)) / ‖p.2.1‖ ^ 2 := by
      simp only [rawLift, swirlCoefficient, axisQuotient, ite_eq_right hR, normalizedCirculation_eq]
      field_simp
    have hlim := (hcirc p hp).div_const (‖p.2.1‖ ^ 2)
    simp only [zero_div] at hlim
    simpa only [swirlPairing, he, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      (hlim.pow 2).mul_const (χ p)
  have hdom : ∀ᶠ n in atTop, ∀ᵐ p ∂volume.restrict K,
      ‖swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ p‖ ≤ C ^ 2 * A := by
    filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    simp only [swirlPairing, Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
    have hs := (sq_le_sq₀ (abs_nonneg _) hC).mpr (hn p hp)
    rw [sq_abs] at hs
    exact mul_le_mul hs (ht p hp) (abs_nonneg _) (sq_nonneg C)
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ => C ^ 2 * (A : ℝ))
    (Eventually.of_forall fun n => (hi n).aestronglyMeasurable) hdom
    (integrableOn_const hK.measure_ne_top) hpoint
  exact ⟨hi, by simpa only [integral_zero] using hlim⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarSources
