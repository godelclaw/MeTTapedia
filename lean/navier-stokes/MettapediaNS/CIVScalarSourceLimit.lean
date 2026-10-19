import MettapediaNS.CIVScalarWeakLimit
import MettapediaNS.CIVCurlForceObservations

/-!
# Disappearance of the actual anisotropic scalar sources

Axial viscosity carries its true squared scale factor. The swirl source
vanishes when the normalized circulation does, using the stated local
swirl bound. That circulation decay is a separate physical obligation.
The computed residual is paid from force amplitudes and its actual curl
identification, with no uniform force derivatives. Local force identities
may hold only for the eventual rescalings on each compact support.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVScalarSourceLimit

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVPotentialRescaling CIVPartialDiffusion CIVLiftedWeakEquation
open CIVScalarWeakLimit CIVScalarAxisLimit CIVCurlForcePairing CIVCurlForceObservations
open _root_.NavierStokes.AxisymmetricFields (Profile)
open scoped Topology ContDiff NNReal

/-- The exact axial viscosity term in the prelimit adjoint equation. -/
def axialPairing (δ : ℝ) (Q : Profile) (Φ : ℝ × LiftSpace → ℝ) (p : ℝ × LiftSpace) : ℝ :=
  δ ^ 2 * lift Q p.1 p.2 *
    directional (0, axialDirection) (directional (0, axialDirection) Φ) p

/-- The exact signed-source pairing before the axial derivative is
reassembled into the prelimit equation. -/
def swirlPairing (F : Profile) (Φ : ℝ × LiftSpace → ℝ) (p : ℝ × LiftSpace) : ℝ :=
  (lift F p.1 p.2) ^ 2 * directional (0, axialDirection) Φ p

/-- The residual is computed from these same velocity and scalar profiles. -/
def residualPairing (δ : ℝ) (B F U Q : Profile) (Φ : ℝ × LiftSpace → ℝ)
    (p : ℝ × LiftSpace) : ℝ :=
  lift (anisotropicResidual δ B F U Q) p.1 p.2 * Φ p

theorem axialPairing_eq_zero_off_support (δ : ℝ) (Q : Profile)
    {Φ : ℝ × LiftSpace → ℝ} {p : ℝ × LiftSpace} (hp : p ∉ tsupport Φ) :
    axialPairing δ Q Φ p = 0 := by
  have hn : p ∉ tsupport (directional (0, axialDirection) Φ) :=
    fun h => hp ((tsupport_fderiv_apply_subset ℝ (0, axialDirection)) h)
  simp [axialPairing, directional, fderiv_of_notMem_tsupport ℝ hn]

theorem swirlPairing_eq_zero_off_support (F : Profile)
    {Φ : ℝ × LiftSpace → ℝ} {p : ℝ × LiftSpace} (hp : p ∉ tsupport Φ) :
    swirlPairing F Φ p = 0 := by
  simp [swirlPairing, directional, fderiv_of_notMem_tsupport ℝ hp]

theorem axialPairing_integrable {Q : Profile} (hQ : ContDiff ℝ ∞ Q)
    (δ : ℝ) {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    Integrable (axialPairing δ Q Φ) volume :=
  (((lift_smooth hQ).continuous.const_mul (δ ^ 2)).mul
    (directional_smooth (directional_smooth hΦ _) _).continuous).integrable_of_hasCompactSupport
    ((directional_compact (directional_compact hc _) _).mul_left)

theorem swirlPairing_integrable {F : Profile} (hF : ContDiff ℝ ∞ F)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    Integrable (swirlPairing F Φ) volume :=
  (((lift_smooth hF).continuous.pow 2).mul
    (directional_smooth hΦ _).continuous).integrable_of_hasCompactSupport
    ((directional_compact hc _).mul_left)

theorem residualPairing_integrable {B F U Q : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (δ : ℝ) {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    Integrable (residualPairing δ B F U Q Φ) volume :=
  ((lift_smooth (CIVPrelimitObservations.residual_smooth hB hF hU hQ δ)).continuous.mul
    hΦ.continuous).integrable_of_hasCompactSupport hc.mul_left

/-- The literal prelimit equation has the same scalar, both diffusion
terms and the quadratic swirl source with their exact signs. -/
theorem weakIntegrand_eq_sources (δ : ℝ) (B F U Q : Profile)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (t : ℝ) (y : LiftSpace) :
    weakIntegrand δ B F U Q (Function.curry Φ) t y =
      partialPairing B U Q Φ (t, y) + axialPairing δ Q Φ (t, y) - swirlPairing F Φ (t, y) := by
  have hfirst : directional axialDirection (Function.curry Φ t) y =
      directional (0, axialDirection) Φ (t, y) :=
    (space_derivative (hΦ.of_le (by simp)) t y axialDirection).symm
  have hsecond : directional axialDirection (directional axialDirection (Function.curry Φ t)) y =
      directional (0, axialDirection) (directional (0, axialDirection) Φ) (t, y) :=
    (space_second_derivative hΦ t y axialDirection).symm
  unfold weakIntegrand partialPairing axialPairing swirlPairing
  rw [hfirst, hsecond]
  ring

/-- The actual tested residual identity resolves the surviving adjoint
pairing into its three disappearing terms. All four integrals are finite
for the stated smooth profiles and compact test. -/
theorem integral_partialPairing_eq_sources {B F U Q : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (δ : ℝ) {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    (∫ p, partialPairing B U Q Φ p) = -(∫ p, residualPairing δ B F U Q Φ p) -
      (∫ p, axialPairing δ Q Φ p) + ∫ p, swirlPairing F Φ p := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  have hiP := partialPairing_integrable hB hU hQ hΦ hc
  have hiA := axialPairing_integrable hQ δ hΦ hc
  have hiS := swirlPairing_integrable hF hΦ hc
  have hiW : Integrable (Function.uncurry (weakIntegrand δ B F U Q (Function.curry Φ))) volume := by
    apply ((hiP.add hiA).sub hiS).congr
    exact Eventually.of_forall fun p => (weakIntegrand_eq_sources δ B F U Q hΦ p.1 p.2).symm
  have hh := weak_residual_identity hB hF hU hQ volume δ (Function.curry Φ) hΦ hc
  have hFubini := integral_prod _ hiW
  change (∫ p : ℝ × LiftSpace,
    weakIntegrand δ B F U Q (Function.curry Φ) p.1 p.2) =
    ∫ t, ∫ y, weakIntegrand δ B F U Q (Function.curry Φ) t y at hFubini
  rw [← hFubini] at hh
  have heR : (∫ p : ℝ × LiftSpace,
      Function.curry Φ p.1 p.2 * anisotropicResidual δ B F U Q (profileAt p.1 p.2)
      ∂volume.prod (volume : Measure LiftSpace)) =
      ∫ p, residualPairing δ B F U Q Φ p := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p => mul_comm _ _
  rw [heR] at hh
  simp_rw [weakIntegrand_eq_sources δ B F U Q hΦ] at hh
  simp only [Prod.mk.eta] at hh
  have hspl := integral_sub (hiP.add hiA) hiS
  have hadd := integral_add hiP hiA
  change (∫ p, partialPairing B U Q Φ p + axialPairing δ Q Φ p - swirlPairing F Φ p) =
    (∫ p, partialPairing B U Q Φ p + axialPairing δ Q Φ p) - ∫ p, swirlPairing F Φ p at hspl
  change (∫ p, partialPairing B U Q Φ p + axialPairing δ Q Φ p) =
    (∫ p, partialPairing B U Q Φ p) + ∫ p, axialPairing δ Q Φ p at hadd
  rw [hspl, hadd] at hh
  linarith

/-- Bounded actual scalars pay the degenerating axial viscosity term
on each compact cylinder, including sets which cross the axis. -/
theorem axial_pairing_tendsto_zero {Q : ℕ → Profile} {δ : ℕ → ℝ}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) (hδ : Tendsto δ atTop (𝓝 0))
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (M : ℝ≥0)
    (hq : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    (∀ n, IntegrableOn (axialPairing (δ n) (Q n) Φ) K) ∧
    Tendsto (fun n => ∫ p in K, axialPairing (δ n) (Q n) Φ p) atTop (𝓝 0) := by
  let χ := directional (0, axialDirection) (directional (0, axialDirection) Φ)
  have hχ : ContDiff ℝ ∞ χ := directional_smooth (directional_smooth hΦ _) _
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  let L := D.toNNReal
  have hb (p : ℝ × LiftSpace) (hp : p ∈ K) : |χ p| ≤ (L : ℝ) := by
    have hh : |χ p| ≤ D := by simpa only [Real.norm_eq_abs] using hD p hp
    exact hh.trans (Real.le_coe_toNNReal D)
  have hi (n : ℕ) : IntegrableOn (axialPairing (δ n) (Q n) Φ) K :=
    ((((lift_smooth (hQ n)).continuous.const_mul (δ n ^ 2)).mul
      hχ.continuous).continuousOn.integrableOn_compact hK)
  have hbound (n : ℕ) : ‖∫ p in K, axialPairing (δ n) (Q n) Φ p‖ ≤
      (volume : Measure (ℝ × LiftSpace)).real K * ((δ n ^ 2) * M * L) := by
    calc
      _ ≤ ∫ _p in K, (δ n ^ 2) * (M : ℝ) * L := by
        apply norm_integral_le_of_norm_le (integrableOn_const hK.measure_ne_top)
        filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
        simp only [axialPairing, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (δ n))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hq n p hp) (sq_nonneg _)) (hb p hp)
          (abs_nonneg _) (mul_nonneg (sq_nonneg _) M.coe_nonneg)
      _ = _ := by simp only [setIntegral_const, smul_eq_mul]
  have hprice := (((hδ.pow 2).mul_const (M : ℝ)).mul_const (L : ℝ)).const_mul
    ((volume : Measure (ℝ × LiftSpace)).real K)
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, mul_zero] at hprice
  exact ⟨hi, squeeze_zero_norm hbound hprice⟩

/-- Local swirl bounds and decay of the actual normalized circulation
`R² F` remove the quadratic swirl flux. The circulation decay is an
explicit input; this theorem does not prove its prelimit barrier. -/
theorem swirl_pairing_tendsto_zero_of_circulation {F : ℕ → Profile}
    (hF : ∀ n, ContDiff ℝ ∞ (F n)) {K : Set (ℝ × LiftSpace)} (hK : IsCompact K)
    (S : ℝ≥0) (hb : ∀ n p, p ∈ K → (lift (F n) p.1 p.2) ^ 2 ≤ S)
    (hcirc : ∀ᵐ p ∂volume.restrict K,
      Tendsto (fun n => ‖p.2.1‖ ^ 2 * lift (F n) p.1 p.2) atTop (𝓝 0))
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    (∀ n, IntegrableOn (swirlPairing (F n) Φ) K) ∧
    Tendsto (fun n => ∫ p in K, swirlPairing (F n) Φ p) atTop (𝓝 0) := by
  let χ := directional (0, axialDirection) Φ
  have hχ : ContDiff ℝ ∞ χ := directional_smooth hΦ _
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  let L := D.toNNReal
  have ht (p : ℝ × LiftSpace) (hp : p ∈ K) : |χ p| ≤ (L : ℝ) := by
    have hh : |χ p| ≤ D := by simpa only [Real.norm_eq_abs] using hD p hp
    exact hh.trans (Real.le_coe_toNNReal D)
  have hi (n : ℕ) : IntegrableOn (swirlPairing (F n) Φ) K :=
    ((((lift_smooth (hF n)).continuous.pow 2).mul hχ.continuous).continuousOn.integrableOn_compact hK)
  have hpoint : ∀ᵐ p ∂volume.restrict K,
      Tendsto (fun n => swirlPairing (F n) Φ p) atTop (𝓝 0) := by
    filter_upwards [hcirc, ae_restrict_of_ae ae_off_axis] with p hp haxis
    have hr : ‖p.2.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr haxis)
    have hf := hp.div_const (‖p.2.1‖ ^ 2)
    simp only [mul_div_cancel_left₀ _ hr, zero_div] at hf
    simpa only [swirlPairing, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] using
      (hf.pow 2).mul_const (χ p)
  have hdom (n : ℕ) : ∀ᵐ p ∂volume.restrict K, ‖swirlPairing (F n) Φ p‖ ≤ (S : ℝ) * L := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    simp only [swirlPairing, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (lift (F n) p.1 p.2))]
    exact mul_le_mul (hb n p hp) (ht p hp) (abs_nonneg _) S.coe_nonneg
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (S : ℝ) * L)
    (fun n => (hi n).aestronglyMeasurable) (integrableOn_const hK.measure_ne_top) hdom hpoint
  exact ⟨hi, by simpa only [integral_zero] using hlim⟩

/-- The computed scalar residual vanishes against the actual compact
test when its identified force has the stated amplitudes. All identities
and amplitude bounds may hold only eventually on that support. -/
theorem residual_pairing_tendsto_zero_of_force {B F U Q Bf Uf : ℕ → Profile} {δ : ℕ → ℝ}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    (hBf : ∀ n, ContDiff ℝ ∞ (Bf n)) (hUf : ∀ n, ContDiff ℝ ∞ (Uf n))
    (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (K : ℝ≥0)
    (hforce : ∀ᶠ n in atTop, ∀ᵐ p : ℝ × LiftSpace, p ∈ tsupport Φ →
      lift (anisotropicResidual (δ n) (B n) (F n) (U n) (Q n)) p.1 p.2 =
        normalizedForceSource (δ n) (Bf n) (Uf n) p.1 p.2)
    (hfr : ∀ᶠ n in atTop, ∀ p, p ∈ tsupport Φ → ‖p.2.1‖ * |lift (Bf n) p.1 p.2| ≤ K)
    (hfz : ∀ᶠ n in atTop, ∀ p, p ∈ tsupport Φ → |lift (Uf n) p.1 p.2| ≤ δ n * K) :
    (∀ n, Integrable (residualPairing (δ n) (B n) (F n) (U n) (Q n) Φ) volume) ∧
    Tendsto (fun n => ∫ p, residualPairing (δ n) (B n) (F n) (U n) (Q n) Φ p)
      atTop (𝓝 0) := by
  refine ⟨fun n => residualPairing_integrable (hB n) (hF n) (hU n) (hQ n) _ hΦ hc, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hforce.and (hfr.and hfz))
  apply (tendsto_add_atTop_iff_nat N).1
  have hh := spacetime_force_pairing_tendsto_zero
    (fun n => hBf (n + N)) (fun n => hUf (n + N)) (fun n => hδ (n + N))
    (hδ0.comp (tendsto_add_atTop_nat N)) hΦ hc K
    (fun n p hp => (hN (n + N) (Nat.le_add_left N n)).2.1 p hp)
    (fun n p hp => (hN (n + N) (Nat.le_add_left N n)).2.2 p hp)
  have he (n : ℕ) :
      (∫ p, residualPairing (δ (n + N)) (B (n + N)) (F (n + N)) (U (n + N)) (Q (n + N)) Φ p) =
      ∫ p : ℝ × LiftSpace, normalizedForceSource (δ (n + N)) (Bf (n + N)) (Uf (n + N)) p.1 p.2 * Φ p := by
    apply integral_congr_ae
    filter_upwards [(hN (n + N) (Nat.le_add_left N n)).1] with p hp
    by_cases hs : p ∈ tsupport Φ
    · dsimp only [residualPairing]
      rw [hp hs]
    · simp [residualPairing, image_eq_zero_of_notMem_tsupport hs]
  simpa only [he] using hh.2

end Mettapedia.FluidDynamics.NavierStokes.CIVScalarSourceLimit
