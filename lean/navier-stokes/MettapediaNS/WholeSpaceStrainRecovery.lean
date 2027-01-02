import MettapediaNS.WholeSpaceStrain
import MettapediaNS.WholeSpacePressureRecovery
import MettapediaNS.WholeSpaceViscousFlow

/-!
# Noncompact vorticity and the physical whole-space strain

The double-Riesz test operators and harmonic uniqueness are imported
from OpenAI's whole-space library. The coefficients below are the actual
derivative and curl of a smooth finite-energy field. Compact support is
required only of the tests used in integration by parts, never of the
physical vorticity.

The main conclusions recover every derivative and strain entry in
Schwartz pairings, including at each slice of an actual Navier--Stokes
evolution. The diagonal and cyclic formulas expose only off-diagonal
Riesz transforms and differences of diagonal transforms. Extending the
pointwise singular kernels to the noncompact source and proving a
geometric continuation estimate are separate obligations.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.WholeSpaceStrainRecovery

open MeasureTheory Set EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev
  EulerMeanVectorIdentities EulerMeanCutoffCurl
open NavierStokesR3 Comparison PressureFunctionals PressureTestBounds
  HarmonicTestFunctionals ConservativeDifference PressureRecovery
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (spatial_partial_contDiff)
open scoped ContDiff

/-- Riesz transforms of Schwartz tests can be paired with noncompact L2
coefficients. Integrability follows from the imported L2 estimate. -/
theorem integrable_l2_riesz_pair {f : Space → ℝ} (hf : MemLp f 2 volume)
    (i j : Fin 3) (ψ : ComplexTest) :
    Integrable (fun x : Space ↦ (f x : ℂ) * rieszTest i j ψ x) := by
  have hp := hf.norm.integrable_mul (RieszTestOperators.memLp_rieszTest i j ψ).norm
  apply hp.mono'
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (RieszTestOperators.memLp_rieszTest i j ψ).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ by simp

/-- The actual coefficient/Riesz-test pairing has the same L2 bound as
the ordinary test pairing. No L1 assumption is added to the coefficient. -/
theorem norm_l2_riesz_pair_le {f : Space → ℝ} (hf : MemLp f 2 volume)
    (i j : Fin 3) (ψ : ComplexTest) :
    ‖∫ x : Space, (f x : ℂ) * rieszTest i j ψ x‖ ≤
      Real.sqrt (l2Sq f) * Real.sqrt (l2Sq (ψ : Space → ℂ)) := by
  calc
    ‖∫ x : Space, (f x : ℂ) * rieszTest i j ψ x‖
        ≤ ∫ x : Space, ‖f x‖ * ‖rieszTest i j ψ x‖ := by
      simpa only [norm_mul, Complex.norm_real] using
        norm_integral_le_integral_norm (fun x : Space ↦ (f x : ℂ) * rieszTest i j ψ x)
    _ ≤ Real.sqrt (l2Sq f) * Real.sqrt (∫ x : Space, ‖rieszTest i j ψ x‖ ^ 2) := by
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg
        (μ := (volume : Measure Space)) (f := fun x ↦ ‖f x‖)
        (g := fun x ↦ ‖rieszTest i j ψ x‖) Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (by simpa using hf.norm)
        (by simpa using (RieszTestOperators.memLp_rieszTest i j ψ).norm)
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, l2Sq] using h
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (RieszTestOperators.integral_norm_sq_rieszTest_le i j ψ))
      (Real.sqrt_nonneg _)

/-- The noncompact L2 coefficient defines a complex-linear Riesz pairing. -/
def l2RieszPairLinear (f : Space → ℝ) (hf : MemLp f 2 volume) (i j : Fin 3) :
    ComplexTest →ₗ[ℂ] ℂ :=
  integralPairLinear f (RieszTestOperators.rieszTestLinear i j)
    (integrable_l2_riesz_pair hf i j)

@[simp] theorem l2RieszPairLinear_apply (f : Space → ℝ) (hf : MemLp f 2 volume)
    (i j : Fin 3) (ψ : ComplexTest) :
    l2RieszPairLinear f hf i j ψ =
      ∫ x : Space, (f x : ℂ) * rieszTest i j ψ x := rfl

/-- Difference between a physical velocity derivative and its
double-Riesz representation. The signs use the negative quadratic
multiplier of the existing Riesz test operator. -/
def gradientDifference (A : SmoothL2Field Space) (i j : Fin 3) : ComplexTest →ₗ[ℂ] ℂ :=
  l2PairLinear (componentField (A.directionalField (axis i)) j).field
      (componentField (A.directionalField (axis i)) j).memLp -
    l2RieszPairLinear (componentField (vorticityField A) (j + 2)).field
      (componentField (vorticityField A) (j + 2)).memLp i (j + 1) +
    l2RieszPairLinear (componentField (vorticityField A) (j + 1)).field
      (componentField (vorticityField A) (j + 1)).memLp i (j + 2)

/-- A common Fourier H^-3 bound makes the difference eligible for the
existing harmonic uniqueness theorem. Its constant is finite on the
given spatial field and is not a future continuation allowance. -/
theorem gradientDifference_bound (A : SmoothL2Field Space) (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : ComplexTest,
      ‖gradientDifference A i j ψ‖ ≤ C * Real.sqrt (fourierHNormSq 3 ψ) := by
  let f := (componentField (A.directionalField (axis i)) j).field
  let a := (componentField (vorticityField A) (j + 2)).field
  let b := (componentField (vorticityField A) (j + 1)).field
  let C := Real.sqrt (l2Sq f) + Real.sqrt (l2Sq a) + Real.sqrt (l2Sq b)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ψ
  have hf := norm_l2_pair_le (componentField (A.directionalField (axis i)) j).memLp ψ
  have ha := norm_l2_riesz_pair_le
    (componentField (vorticityField A) (j + 2)).memLp i (j + 1) ψ
  have hb := norm_l2_riesz_pair_le
    (componentField (vorticityField A) (j + 1)).memLp i (j + 2) ψ
  calc
    ‖gradientDifference A i j ψ‖
        ≤ ‖∫ x : Space, (f x : ℂ) * ψ x‖ +
          ‖∫ x : Space, (a x : ℂ) * rieszTest i (j + 1) ψ x‖ +
          ‖∫ x : Space, (b x : ℂ) * rieszTest i (j + 2) ψ x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ Real.sqrt (l2Sq f) * Real.sqrt (l2Sq (ψ : Space → ℂ)) +
        Real.sqrt (l2Sq a) * Real.sqrt (l2Sq (ψ : Space → ℂ)) +
        Real.sqrt (l2Sq b) * Real.sqrt (l2Sq (ψ : Space → ℂ)) :=
      add_le_add (add_le_add hf ha) hb
    _ = C * Real.sqrt (l2Sq (ψ : Space → ℂ)) := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_l2Sq_test_le ψ) (by dsimp [C]; positivity)

@[simp] theorem gradientDifference_apply (A : SmoothL2Field Space) (i j : Fin 3)
    (ψ : ComplexTest) :
    gradientDifference A i j ψ =
      (∫ x : Space, ((componentField (A.directionalField (axis i)) j).field x : ℂ) * ψ x) -
        pressurePair i (j + 1) (componentField (vorticityField A) (j + 2)).field ψ +
        pressurePair i (j + 2) (componentField (vorticityField A) (j + 1)).field ψ := rfl

theorem laplacian_eq_scalarLaplacian {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    Laplacian.laplacian f = scalarLaplacian f := by
  funext x
  rw [EulerMeanHarmonic.laplacian_eq_coordinate_sum f hf x]
  rfl

theorem component_directional_eq_partial (A : SmoothL2Field Space) (i j : Fin 3) :
    (componentField (A.directionalField (axis i)) j).field =
      spatialPartial i (componentField A j).field := by
  funext x
  exact (componentField_partial A j i x).symm

/-- Green's identity needs compact support only of the test. -/
theorem integral_mul_scalarLaplacian_eq {f ψ : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x, f x * scalarLaplacian ψ x) = ∫ x, scalarLaplacian f x * ψ x := by
  have hleft (i : Fin 3) :
      Integrable (fun x ↦ f x * spatialPartial i (spatialPartial i ψ) x) :=
    (hf.continuous.mul (spatial_partial_contDiff (spatial_partial_contDiff hψ i) i).continuous).integrable_of_hasCompactSupport
        (CompactEnergy.compact_partial (CompactEnergy.compact_partial hcψ i) i).mul_left
  have hright (i : Fin 3) :
      Integrable (fun x ↦ spatialPartial i (spatialPartial i f) x * ψ x) :=
    ((spatial_partial_contDiff (spatial_partial_contDiff hf i) i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hcψ.mul_left
  simp_rw [scalarLaplacian, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ hleft i),
    integral_finsetSum _ (fun i _ ↦ hright i)]
  apply Finset.sum_congr rfl
  intro i _
  exact WholeSpaceBiotSavart.integral_mul_partial_partial_eq hψ hcψ hf i i

/-- The compact weak Poisson equation for the actual velocity component,
without a support condition on velocity or vorticity. -/
theorem integral_component_mul_laplacian (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (j : Fin 3) {ψ : Space → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x, (componentField A j).field x * scalarLaplacian ψ x) =
      (∫ x, (componentField (vorticityField A) (j + 2)).field x *
        spatialPartial (j + 1) ψ x) -
      (∫ x, (componentField (vorticityField A) (j + 1)).field x *
        spatialPartial (j + 2) ψ x) := by
  let a := (componentField (vorticityField A) (j + 2)).field
  let b := (componentField (vorticityField A) (j + 1)).field
  have ha : ContDiff ℝ ∞ a := (componentField (vorticityField A) (j + 2)).smooth
  have hb : ContDiff ℝ ∞ b := (componentField (vorticityField A) (j + 1)).smooth
  have hpoint : scalarLaplacian (componentField A j).field =
      fun x ↦ spatialPartial (j + 2) b x - spatialPartial (j + 1) a x := by
    rw [← laplacian_eq_scalarLaplacian (componentField A j).smooth]
    exact funext (componentField_laplacian A hdiv j)
  have hia : Integrable (fun x ↦ spatialPartial (j + 1) a x * ψ x) :=
    ((spatial_partial_contDiff ha _).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hcψ.mul_left
  have hib : Integrable (fun x ↦ spatialPartial (j + 2) b x * ψ x) :=
    ((spatial_partial_contDiff hb _).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hcψ.mul_left
  have hpa := CompactEnergy.integral_mul_partial hψ ha hcψ (j + 1)
  have hpb := CompactEnergy.integral_mul_partial hψ hb hcψ (j + 2)
  rw [integral_mul_scalarLaplacian_eq (componentField A j).smooth hψ hcψ, hpoint]
  simp_rw [sub_mul]
  rw [integral_sub hib hia]
  have hea : (∫ x, spatialPartial (j + 1) a x * ψ x) =
      -(∫ x, a x * spatialPartial (j + 1) ψ x) := by
    simpa only [mul_comm (ψ _)] using hpa
  have heb : (∫ x, spatialPartial (j + 2) b x * ψ x) =
      -(∫ x, b x * spatialPartial (j + 2) ψ x) := by
    simpa only [mul_comm (ψ _)] using hpb
  rw [hea, heb]
  ring

/-- The same physical Poisson identity after one derivative. -/
theorem integral_gradient_mul_laplacian (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (i j : Fin 3) {ψ : Space → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x, (componentField (A.directionalField (axis i)) j).field x *
      scalarLaplacian ψ x) =
      -(∫ x, (componentField (vorticityField A) (j + 2)).field x *
        spatialPartial i (spatialPartial (j + 1) ψ) x) +
      (∫ x, (componentField (vorticityField A) (j + 1)).field x *
        spatialPartial i (spatialPartial (j + 2) ψ) x) := by
  have hibp := CompactEnergy.integral_mul_partial (scalarLaplacian_contDiff hψ)
    (componentField A j).smooth (compact_scalarLaplacian hcψ) i
  rw [component_directional_eq_partial]
  calc
    (∫ x, spatialPartial i (componentField A j).field x * scalarLaplacian ψ x)
        = -(∫ x, (componentField A j).field x * spatialPartial i (scalarLaplacian ψ) x) := by
      simpa only [mul_comm (scalarLaplacian ψ _)] using hibp
    _ = -(∫ x, (componentField A j).field x * scalarLaplacian (spatialPartial i ψ) x) := by
      simp_rw [partial_scalarLaplacian hψ]
    _ = _ := by
      have h := integral_component_mul_laplacian A hdiv j (ψ := spatialPartial i ψ)
        (spatial_partial_contDiff hψ i) (CompactEnergy.compact_partial hcψ i)
      have h' := congrArg Neg.neg h
      simp_rw [partial_comm hψ (j + 1) i, partial_comm hψ (j + 2) i] at h'
      linarith

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual derivative and its Riesz representation have the
same compact weak Poisson equation, with the exact multiplier signs. -/
theorem gradientDifference_laplacian_realTest (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (i j : Fin 3) (ψ : Space → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    gradientDifference A i j (laplacianCLM (realTest ψ hψ hcψ)) = 0 := by
  rw [gradientDifference_apply, RieszTestOperators.pressurePair_laplacianCLM,
    RieszTestOperators.pressurePair_laplacianCLM]
  simp only [laplacianCLM_realTest, partialCLM_realTest, realTest_apply,
    ← Complex.ofReal_mul, integral_complex_ofReal]
  rw [integral_gradient_mul_laplacian A hdiv i j hψ hcψ]
  push_cast
  ring

/-- Harmonic uniqueness identifies the noncompact physical derivative;
no kernel or stretching representation is inserted as a hypothesis. -/
theorem gradientDifference_eq_zero (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (i j : Fin 3) :
    gradientDifference A i j = 0 := by
  obtain ⟨C, hC, hb⟩ := gradientDifference_bound A i j
  apply HarmonicTestFunctionals.eq_zero_of_compact_harmonic (gradientDifference A i j) hC hb
  apply compact_harmonic_of_real
  intro ψ hψ hcψ
  exact gradientDifference_laplacian_realTest A hdiv i j ψ hψ hcψ

/-- **Noncompact whole-space derivative recovery.** The actual gradient
is the double-Riesz transform of the actual curl, in every Schwartz
pairing. Only the usual smooth L2 jets and divergence-free condition
are required of the physical field. -/
theorem integral_gradient_mul_eq_riesz (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (i j : Fin 3) (ψ : ComplexTest) :
    (∫ x : Space, ((fderiv ℝ A.field x (axis i)) j : ℂ) * ψ x) =
      pressurePair i (j + 1) (componentField (vorticityField A) (j + 2)).field ψ -
      pressurePair i (j + 2) (componentField (vorticityField A) (j + 1)).field ψ := by
  have h := congrArg (fun F : ComplexTest →ₗ[ℂ] ℂ ↦ F ψ)
    (gradientDifference_eq_zero A hdiv i j)
  simp only [gradientDifference_apply, LinearMap.zero_apply,
    componentField_apply, directionalField_field] at h
  linear_combination h

/-- The actual symmetric derivative inherits the exact noncompact Riesz
representation. Its diagonal local terms cancel in the symmetric sum. -/
theorem integral_strain_mul_eq_riesz (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (i j : Fin 3) (ψ : ComplexTest) :
    (∫ x : Space, (strainRateApply A.field x (axis j) i : ℂ) * ψ x) =
      ((pressurePair j (i + 1) (componentField (vorticityField A) (i + 2)).field ψ -
          pressurePair j (i + 2) (componentField (vorticityField A) (i + 1)).field ψ) +
        (pressurePair i (j + 1) (componentField (vorticityField A) (j + 2)).field ψ -
          pressurePair i (j + 2) (componentField (vorticityField A) (j + 1)).field ψ)) / 2 := by
  have hpoint (x : Space) : strainRateApply A.field x (axis j) i =
      ((fderiv ℝ A.field x (axis j)) i + (fderiv ℝ A.field x (axis i)) j) / 2 := by
    have h := WholeSpaceBiotSavart.strainRateApply_axis_apply
      (A.smooth.differentiable (by simp) x) i j
    have hj : EulerBlowup.pd3 j (fun y ↦ A.field y i) x =
        (fderiv ℝ A.field x (axis j)) i := componentField_partial A i j x
    have hi : EulerBlowup.pd3 i (fun y ↦ A.field y j) x =
        (fderiv ℝ A.field x (axis i)) j := componentField_partial A j i x
    rw [hj, hi] at h
    exact h
  have hji : Integrable (fun x : Space ↦ ((fderiv ℝ A.field x (axis j)) i : ℂ) * ψ x) :=
    integrable_l2_pair (componentField (A.directionalField (axis j)) i).memLp ψ
  have hij : Integrable (fun x : Space ↦ ((fderiv ℝ A.field x (axis i)) j : ℂ) * ψ x) :=
    integrable_l2_pair (componentField (A.directionalField (axis i)) j).memLp ψ
  calc
    (∫ x : Space, (strainRateApply A.field x (axis j) i : ℂ) * ψ x) =
        ∫ x : Space, (((fderiv ℝ A.field x (axis j)) i : ℂ) * ψ x +
          ((fderiv ℝ A.field x (axis i)) j : ℂ) * ψ x) / 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [hpoint x]
        push_cast
        ring
    _ = ((∫ x : Space, ((fderiv ℝ A.field x (axis j)) i : ℂ) * ψ x) +
        (∫ x : Space, ((fderiv ℝ A.field x (axis i)) j : ℂ) * ψ x)) / 2 := by
      rw [integral_div, integral_add hji hij]
    _ = _ := by rw [integral_gradient_mul_eq_riesz A hdiv j i,
      integral_gradient_mul_eq_riesz A hdiv i j]

/-- Diagonal strain uses off-diagonal Riesz transforms only. -/
theorem integral_strain_diagonal_mul_eq_riesz (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (i : Fin 3) (ψ : ComplexTest) :
    (∫ x : Space, (strainRateApply A.field x (axis i) i : ℂ) * ψ x) =
      pressurePair i (i + 1) (componentField (vorticityField A) (i + 2)).field ψ -
        pressurePair i (i + 2) (componentField (vorticityField A) (i + 1)).field ψ := by
  have h := integral_strain_mul_eq_riesz A hdiv i i ψ
  convert h using 1
  ring

/-- The two diagonal Riesz terms in an off-diagonal strain entry occur
as their difference, retaining cancellation of the local isotropic term. -/
theorem integral_strain_cyclic_mul_eq_riesz (A : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x = 0) (i : Fin 3) (ψ : ComplexTest) :
    (∫ x : Space, (strainRateApply A.field x (axis (i + 1)) i : ℂ) * ψ x) =
      ((pressurePair (i + 1) (i + 1) (componentField (vorticityField A) (i + 2)).field ψ -
          pressurePair i i (componentField (vorticityField A) (i + 2)).field ψ) -
        pressurePair (i + 1) (i + 2) (componentField (vorticityField A) (i + 1)).field ψ +
        pressurePair i (i + 2) (componentField (vorticityField A) i).field ψ) / 2 := by
  have h := integral_strain_mul_eq_riesz A hdiv i (i + 1) ψ
  have h₁ : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have h₂ : i + 1 + 2 = i := by fin_cases i <;> rfl
  rw [h₁, h₂] at h
  convert h using 1
  ring

/-- The noncompact recovery applies directly to each spatial slice of an
actual unforced whole-space Navier--Stokes evolution. Its solenoidality
supplies the divergence condition; no additional physical bound is used. -/
theorem integral_strain_evolution_mul_eq_riesz {ν T : ℝ} {hT : 0 ≤ T}
    (U : WholeSpaceViscousFlow.NSEvolution ν T hT) (t : Icc (0 : ℝ) T)
    (i j : Fin 3) (ψ : ComplexTest) :
    (∫ x : Space, (strainRateApply (U.velocity t).field x (axis j) i : ℂ) * ψ x) =
      ((pressurePair j (i + 1) (componentField (vorticityField (U.velocity t)) (i + 2)).field ψ -
          pressurePair j (i + 2) (componentField (vorticityField (U.velocity t)) (i + 1)).field ψ) +
        (pressurePair i (j + 1) (componentField (vorticityField (U.velocity t)) (j + 2)).field ψ -
          pressurePair i (j + 2) (componentField (vorticityField (U.velocity t)) (j + 1)).field ψ)) / 2 :=
  integral_strain_mul_eq_riesz (U.velocity t)
    (EulerMeanClassical.solenoidal_representative_divergence _ (U.solenoidal t) _
      (U.velocity t).smooth (U.velocity t).toLp_ae) i j ψ

end Mettapedia.FluidDynamics.NavierStokes.WholeSpaceStrainRecovery
